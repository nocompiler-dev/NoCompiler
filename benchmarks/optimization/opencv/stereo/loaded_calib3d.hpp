#pragma once
#include <opencv2/calib3d.hpp>
#include <dlfcn.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <sys/stat.h>
#include <sys/sysmacros.h>

// Check the executable mapping behind the resolved symbol against the file's
// device/inode. QEMU user-mode exposes the guest mappings through /proc/self/maps.
static bool mappedCalib3d(const void* entry, const struct stat& file) {
    FILE* maps=std::fopen("/proc/self/maps","r");
    if (!maps) return false;
    char line[4096];
    bool match=false;
    while (std::fgets(line,sizeof(line),maps)) {
        unsigned long long start=0,end=0,inode=0,offset=0;
        unsigned maj=0,min=0;
        char perms[5]{};
        if (std::sscanf(line,"%llx-%llx %4s %llx %x:%x %llu",&start,&end,perms,&offset,&maj,&min,&inode)!=7) continue;
        const uintptr_t address=reinterpret_cast<uintptr_t>(entry);
        if (start<=address && address<end) {
            match=perms[2]=='x' && maj==major(file.st_dev) && min==minor(file.st_dev) && inode==file.st_ino;
            break;
        }
    }
    std::fclose(maps);
    return match;
}

// Identify the actual dynamic definitions of all matcher/projection entry
// points. dlsym avoids executable PLT trampolines on native GCC builds.
static bool reportCalib3d() {
    const char* symbols[]={
        "_ZN2cv10StereoSGBM6createEiiiiiiiiiii",
        "_ZN2cv8StereoBM6createEii",
        "_ZN2cv18reprojectImageTo3DERKNS_11_InputArrayERKNS_12_OutputArrayES2_bi"
    };
    char* path=nullptr;
    struct stat identity{};
    for (const char* symbol: symbols) {
        void* entry=dlsym(RTLD_DEFAULT,symbol);
        Dl_info info{};
        if (!entry || !dladdr(entry,&info) || !info.dli_fname) {
            std::fprintf(stderr,"cannot identify loaded calib3d symbol: %s\n",symbol);
            std::free(path);
            return false;
        }
        char* resolved=realpath(info.dli_fname,nullptr);
        struct stat file{};
        if (!resolved || stat(resolved,&file)!=0 || !mappedCalib3d(entry,file) ||
            (path && (std::strcmp(path,resolved)!=0 || file.st_dev!=identity.st_dev || file.st_ino!=identity.st_ino))) {
            std::fprintf(stderr,"inconsistent loaded calib3d symbol: %s\n",symbol);
            std::free(resolved);
            std::free(path);
            return false;
        }
        if (!path) {path=resolved;identity=file;}
        else std::free(resolved);
    }
    std::fprintf(stderr,"NC_CALIB3D_LOADED=%s\nNC_CALIB3D_MAPPED=%u:%u:%llu\n",path,
                 major(identity.st_dev),minor(identity.st_dev),static_cast<unsigned long long>(identity.st_ino));
    std::free(path);
    return true;
}
