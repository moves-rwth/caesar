# Z3 5.5 names its static MSVC archive libz3-static.lib, but z3-sys 0.9.3 links libz3.lib.
# Apply the override after Z3 has defined the target and set its output name.
include_guard(GLOBAL)
if(CMAKE_PROJECT_NAME STREQUAL "Z3" AND DEFINED Z3_BUILD_LIBZ3_SHARED AND NOT Z3_BUILD_LIBZ3_SHARED)
    cmake_language(DEFER CALL set_target_properties libz3 PROPERTIES ARCHIVE_OUTPUT_NAME libz3)
endif()
