#[tokio::main]
async fn main() -> std::process::ExitCode {
    caesar::CaesarCli::main().await
}
