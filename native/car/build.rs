fn main() {
    println!("cargo:rerun-if-changed=lean_car.c");
    println!("cargo:rerun-if-env-changed=LEAN_INCLUDE_DIR");
    let include = std::env::var_os("LEAN_INCLUDE_DIR").expect("Lake supplies LEAN_INCLUDE_DIR");
    cc::Build::new()
        .file("lean_car.c")
        .include(include)
        .compile("lean_car");
}
