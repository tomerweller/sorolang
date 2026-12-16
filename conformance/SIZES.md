# WASM sizes across Stellar, OpenZeppelin and Blend

Across the same 98 cases, the median reduction relative to Rust is **25.4% deployable** and **40.5% core**. [Methodology](README.md#current-measurements) · [Artifact hashes](status.json)

Byte pairs are **Soro / Rust**. Core counts the eight-byte header and original encoded standard sections. It excludes every custom section including framing and is not a deployment artifact. Deployable = core + custom. Spec is the `contractspecv0` subset of custom. Changes are relative to Rust; positive means larger in Soro.

| Artifact | Deployable | Change | Core | Change | Custom | Spec |
|---|---:|---:|---:|---:|---:|---:|
| `account` | 2,878 / 6,957 | -58.6% | 2,324 / 3,925 | -40.8% | 554 / 3,032 | 522 / 2,802 |
| `alloc` | 317 / 2,197 | -85.6% | 220 / 1,809 | -87.8% | 97 / 388 | 65 / 158 |
| `atomic_multiswap` | 1,600 / 1,801 | -11.2% | 1,290 / 1,293 | -0.2% | 310 / 508 | 278 / 278 |
| `atomic_swap` | 1,146 / 1,634 | -29.9% | 836 / 1,202 | -30.4% | 310 / 432 | 278 / 202 |
| `bls_signature` | 3,381 / 4,406 | -23.3% | 779 / 1,606 | -51.5% | 2,602 / 2,800 | 2,570 / 2,570 |
| `cross_contract/contract_a` | 202 / 477 | -57.7% | 93 / 170 | -45.3% | 109 / 307 | 77 / 77 |
| `cross_contract/contract_b` | 273 / 688 | -60.3% | 140 / 357 | -60.8% | 133 / 331 | 101 / 101 |
| `custom_types` | 611 / 1,164 | -47.5% | 297 / 652 | -54.4% | 314 / 512 | 282 / 282 |
| `deep_contract_auth` | 1,032 / 1,740 | -40.7% | 641 / 1,248 | -48.6% | 391 / 492 | 295 / 262 |
| `deployer/contract` | 301 / 593 | -49.2% | 164 / 258 | -36.4% | 137 / 335 | 105 / 105 |
| `deployer/deployer` | 661 / 1,043 | -36.6% | 267 / 451 | -40.8% | 394 / 592 | 362 / 362 |
| `errors` | 488 / 748 | -34.8% | 206 / 268 | -23.1% | 282 / 480 | 250 / 250 |
| `eth_abi` | 451 / 7,452 | -93.9% | 285 / 7,088 | -96.0% | 166 / 364 | 134 / 134 |
| `events` | 469 / 916 | -48.8% | 223 / 472 | -52.8% | 246 / 444 | 214 / 214 |
| `fuzzing` | 2,479 / 3,300 | -24.9% | 2,041 / 2,664 | -23.4% | 438 / 636 | 406 / 406 |
| `groth16_verifier/contracts/bls12_381_verifier` | 1,630 / 4,935 | -67.0% | 1,100 / 4,170 | -73.6% | 530 / 765 | 498 / 498 |
| `groth16_verifier/contracts/bn254_verifier` | 1,580 / 3,830 | -58.7% | 1,050 / 3,065 | -65.7% | 530 / 765 | 498 / 498 |
| `hello_world` | 229 / 626 | -63.4% | 128 / 327 | -60.9% | 101 / 299 | 69 / 69 |
| `import_ark_bn254` | 1,122 / 44,911 | -97.5% | 928 / 44,519 | -97.9% | 194 / 392 | 162 / 162 |
| `increment` | 346 / 613 | -43.6% | 197 / 266 | -25.9% | 149 / 347 | 117 / 117 |
| `increment_with_fuzz` | 346 / 613 | -43.6% | 197 / 266 | -25.9% | 149 / 347 | 117 / 117 |
| `increment_with_pause` | 628 / 921 | -31.8% | 354 / 449 | -21.2% | 274 / 472 | 242 / 242 |
| `liquidity_pool` | 4,954 / 8,862 | -44.1% | 4,372 / 8,017 | -45.5% | 582 / 845 | 550 / 550 |
| `logging` | 233 / 432 | -46.1% | 136 / 137 | -0.7% | 97 / 295 | 65 / 65 |
| `merkle_distribution` | 2,023 / 3,668 | -44.8% | 893 / 2,340 | -61.8% | 1,130 / 1,328 | 1,098 / 1,098 |
| `mint-lock` | 2,966 / 4,565 | -35.0% | 1,784 / 3,185 | -44.0% | 1,182 / 1,380 | 1,150 / 1,150 |
| `ml_dsa_account` | 2,821 / 3,455 | -18.4% | 315 / 751 | -58.1% | 2,506 / 2,704 | 2,474 / 2,474 |
| `modular_account` | 3,174 / 3,812 | -16.7% | 572 / 1,012 | -43.5% | 2,602 / 2,800 | 2,570 / 2,570 |
| `multisig_1_of_n_account/contract` | 3,148 / 3,798 | -17.1% | 478 / 930 | -48.6% | 2,670 / 2,868 | 2,638 / 2,638 |
| `other_custom_types` | 4,537 / 10,181 | -55.4% | 1,383 / 6,829 | -79.7% | 3,154 / 3,352 | 3,122 / 3,122 |
| `pause` | 283 / 593 | -52.3% | 158 / 270 | -41.5% | 125 / 323 | 93 / 93 |
| `privacy-pools/contract` | 16,996 / 30,217 | -43.8% | 12,518 / 25,504 | -50.9% | 4,478 / 4,713 | 4,446 / 4,446 |
| `simple_account` | 2,805 / 3,428 | -18.2% | 315 / 740 | -57.4% | 2,490 / 2,688 | 2,458 / 2,458 |
| `single_offer` | 2,326 / 4,404 | -47.2% | 1,680 / 3,560 | -52.8% | 646 / 844 | 614 / 614 |
| `timelock` | 1,720 / 3,005 | -42.8% | 1,302 / 2,389 | -45.5% | 418 / 616 | 386 / 386 |
| `token` | 4,903 / 6,788 | -27.8% | 3,373 / 5,060 | -33.3% | 1,530 / 1,728 | 1,498 / 1,498 |
| `ttl` | 887 / 1,355 | -34.5% | 337 / 607 | -44.5% | 550 / 748 | 518 / 518 |
| `upgradeable_contract/new_contract` | 746 / 1,446 | -48.4% | 476 / 978 | -51.3% | 270 / 468 | 238 / 238 |
| `upgradeable_contract/old_contract` | 484 / 980 | -50.6% | 286 / 584 | -51.0% | 198 / 396 | 166 / 166 |
| `workspace/contract_a` | 202 / 477 | -57.7% | 93 / 170 | -45.3% | 109 / 307 | 77 / 77 |
| `workspace/contract_b` | 273 / 688 | -60.3% | 140 / 357 | -60.8% | 133 / 331 | 101 / 101 |
| `examples/confidential/allowlist-policy` | 14,853 / 17,057 | -12.9% | 5,099 / 7,068 | -27.9% | 9,754 / 9,989 | 9,722 / 9,722 |
| `examples/confidential/auditor` | 15,478 / 19,440 | -20.4% | 5,608 / 9,335 | -39.9% | 9,870 / 10,105 | 9,838 / 9,838 |
| `examples/confidential/compliant-token` | 49,098 / 65,999 | -25.6% | 22,851 / 39,517 | -42.2% | 26,247 / 26,482 | 26,215 / 26,215 |
| `examples/confidential/factory` | 5,482 / 7,092 | -22.7% | 1,156 / 2,531 | -54.3% | 4,326 / 4,561 | 4,294 / 4,294 |
| `examples/fee-forwarder-permissioned` | 17,187 / 20,728 | -17.1% | 6,669 / 9,975 | -33.1% | 10,518 / 10,753 | 10,486 / 10,486 |
| `examples/fee-forwarder-permissionless` | 2,617 / 4,428 | -40.9% | 1,223 / 2,799 | -56.3% | 1,394 / 1,629 | 1,362 / 1,362 |
| `examples/fungible-allowlist` | 25,958 / 29,162 | -11.0% | 8,667 / 11,636 | -25.5% | 17,291 / 17,526 | 17,259 / 17,259 |
| `examples/fungible-blocklist` | 25,410 / 28,508 | -10.9% | 8,255 / 11,118 | -25.8% | 17,155 / 17,390 | 17,123 / 17,123 |
| `examples/fungible-capped` | 10,288 / 12,008 | -14.3% | 3,542 / 5,027 | -29.5% | 6,746 / 6,981 | 6,714 / 6,714 |
| `examples/fungible-governor/governor` | 21,962 / 26,159 | -16.0% | 6,624 / 10,586 | -37.4% | 15,338 / 15,573 | 15,306 / 15,306 |
| `examples/fungible-governor/token` | 21,982 / 23,623 | -6.9% | 8,640 / 10,046 | -14.0% | 13,342 / 13,577 | 13,310 / 13,310 |
| `examples/fungible-governor-timelock/governor` | 21,776 / 27,003 | -19.4% | 6,650 / 11,642 | -42.9% | 15,126 / 15,361 | 15,094 / 15,094 |
| `examples/fungible-governor-timelock/token` | 21,982 / 23,623 | -6.9% | 8,640 / 10,046 | -14.0% | 13,342 / 13,577 | 13,310 / 13,310 |
| `examples/fungible-merkle-airdrop` | 2,299 / 4,185 | -45.1% | 1,141 / 2,792 | -59.1% | 1,158 / 1,393 | 1,126 / 1,126 |
| `examples/fungible-pausable` | 8,729 / 10,940 | -20.2% | 4,271 / 6,247 | -31.6% | 4,458 / 4,693 | 4,426 / 4,426 |
| `examples/fungible-vault` | 26,528 / 34,372 | -22.8% | 7,517 / 15,126 | -50.3% | 19,011 / 19,246 | 18,979 / 18,979 |
| `examples/fungible-votes` | 23,908 / 25,796 | -7.3% | 8,886 / 10,539 | -15.7% | 15,022 / 15,257 | 14,990 / 14,990 |
| `examples/merkle-voting` | 2,802 / 4,577 | -38.8% | 1,584 / 3,124 | -49.3% | 1,218 / 1,453 | 1,186 / 1,186 |
| `examples/multisig-smart-account/account` | 35,626 / 47,601 | -25.2% | 13,439 / 25,179 | -46.6% | 22,187 / 22,422 | 22,155 / 22,155 |
| `examples/multisig-smart-account/ed25519-verifier` | 1,178 / 1,823 | -35.4% | 328 / 738 | -55.6% | 850 / 1,085 | 818 / 818 |
| `examples/multisig-smart-account/factory` | 5,873 / 7,159 | -18.0% | 1,743 / 2,794 | -37.6% | 4,130 / 4,365 | 4,098 / 4,098 |
| `examples/multisig-smart-account/spending-limit-policy` | 13,237 / 16,423 | -19.4% | 4,703 / 7,654 | -38.6% | 8,534 / 8,769 | 8,502 / 8,502 |
| `examples/multisig-smart-account/threshold-policy` | 8,662 / 13,613 | -36.4% | 1,356 / 6,072 | -77.7% | 7,306 / 7,541 | 7,274 / 7,274 |
| `examples/multisig-smart-account/webauthn-verifier` | 10,453 / 12,290 | -14.9% | 8,183 / 9,785 | -16.4% | 2,270 / 2,505 | 2,238 / 2,238 |
| `examples/multisig-smart-account/weighted-threshold-policy` | 10,336 / 16,289 | -36.5% | 2,718 / 8,436 | -67.8% | 7,618 / 7,853 | 7,586 / 7,586 |
| `examples/nft-access-control` | 24,894 / 28,773 | -13.5% | 8,179 / 11,823 | -30.8% | 16,715 / 16,950 | 16,683 / 16,683 |
| `examples/nft-consecutive` | 10,546 / 12,835 | -17.8% | 5,720 / 7,774 | -26.4% | 4,826 / 5,061 | 4,794 / 4,794 |
| `examples/nft-enumerable` | 15,940 / 18,983 | -16.0% | 4,982 / 7,790 | -36.0% | 10,958 / 11,193 | 10,926 / 10,926 |
| `examples/nft-royalties` | 26,714 / 31,580 | -15.4% | 9,103 / 13,734 | -33.7% | 17,611 / 17,846 | 17,579 / 17,579 |
| `examples/nft-sequential-minting` | 13,142 / 15,870 | -17.2% | 3,692 / 6,185 | -40.3% | 9,450 / 9,685 | 9,418 / 9,418 |
| `examples/ownable` | 4,518 / 5,715 | -20.9% | 1,588 / 2,550 | -37.7% | 2,930 / 3,165 | 2,898 / 2,898 |
| `examples/pausable` | 1,475 / 2,619 | -43.7% | 721 / 1,630 | -55.8% | 754 / 989 | 722 / 722 |
| `examples/rwa/claim-issuer` | 9,063 / 13,439 | -32.6% | 4,433 / 8,574 | -48.3% | 4,630 / 4,865 | 4,598 / 4,598 |
| `examples/rwa/claim-topics-and-issuers` | 20,164 / 24,042 | -16.1% | 7,782 / 11,425 | -31.9% | 12,382 / 12,617 | 12,350 / 12,350 |
| `examples/rwa/compliance` | 24,575 / 30,223 | -18.7% | 7,644 / 13,057 | -41.5% | 16,931 / 17,166 | 16,899 / 16,899 |
| `examples/rwa/compliance-country-allow` | 24,134 / 28,228 | -14.5% | 8,880 / 12,739 | -30.3% | 15,254 / 15,489 | 15,222 / 15,222 |
| `examples/rwa/compliance-country-restrict` | 24,202 / 28,296 | -14.5% | 8,904 / 12,763 | -30.2% | 15,298 / 15,533 | 15,266 / 15,266 |
| `examples/rwa/compliance-initial-lockup-period` | 26,870 / 30,248 | -11.2% | 10,015 / 13,158 | -23.9% | 16,855 / 17,090 | 16,823 / 16,823 |
| `examples/rwa/compliance-max-balance` | 24,272 / 27,585 | -12.0% | 8,398 / 11,476 | -26.8% | 15,874 / 16,109 | 15,842 / 15,842 |
| `examples/rwa/compliance-supply-limit` | 22,413 / 25,561 | -12.3% | 6,927 / 9,840 | -29.6% | 15,486 / 15,721 | 15,454 / 15,454 |
| `examples/rwa/compliance-time-transfers-limits` | 25,278 / 28,582 | -11.6% | 8,619 / 11,688 | -26.3% | 16,659 / 16,894 | 16,627 / 16,627 |
| `examples/rwa/compliance-transfer-allow` | 21,647 / 24,575 | -11.9% | 6,565 / 9,258 | -29.1% | 15,082 / 15,317 | 15,050 / 15,050 |
| `examples/rwa/identity` | 7,428 / 10,589 | -29.9% | 2,858 / 5,784 | -50.6% | 4,570 / 4,805 | 4,538 / 4,538 |
| `examples/rwa/identity-registry` | 13,400 / 18,575 | -27.9% | 8,386 / 13,326 | -37.1% | 5,014 / 5,249 | 4,982 / 4,982 |
| `examples/rwa/identity-verifier` | 17,455 / 19,621 | -11.0% | 6,689 / 8,620 | -22.4% | 10,766 / 11,001 | 10,734 / 10,734 |
| `examples/rwa/token` | 35,529 / 41,575 | -14.5% | 13,486 / 19,297 | -30.1% | 22,043 / 22,278 | 22,011 / 22,011 |
| `examples/sac-admin-generic` | 7,487 / 10,155 | -26.3% | 2,929 / 5,362 | -45.4% | 4,558 / 4,793 | 4,526 / 4,526 |
| `examples/sac-admin-wrapper` | 15,630 / 18,005 | -13.2% | 5,352 / 7,492 | -28.6% | 10,278 / 10,513 | 10,246 / 10,246 |
| `examples/timelock-controller` | 24,298 / 29,162 | -16.7% | 7,863 / 12,492 | -37.1% | 16,435 / 16,670 | 16,403 / 16,403 |
| `examples/upgradeable/lazy-v1` | 13,528 / 15,884 | -14.8% | 4,850 / 6,971 | -30.4% | 8,678 / 8,913 | 8,646 / 8,646 |
| `examples/upgradeable/lazy-v2` | 13,500 / 16,409 | -17.7% | 4,534 / 7,208 | -37.1% | 8,966 / 9,201 | 8,934 / 8,934 |
| `examples/upgradeable/upgrader` | 1,079 / 1,819 | -40.7% | 605 / 1,110 | -45.5% | 474 / 709 | 442 / 442 |
| `examples/upgradeable/v1` | 20,315 / 23,425 | -13.3% | 8,125 / 11,000 | -26.1% | 12,190 / 12,425 | 12,158 / 12,158 |
| `examples/upgradeable/v2` | 24,918 / 28,429 | -12.4% | 7,823 / 11,099 | -29.5% | 17,095 / 17,330 | 17,063 / 17,063 |
| `blend/backstop` | 18,166 / 30,772 | -41.0% | 16,040 / 26,652 | -39.8% | 2,126 / 4,120 | 2,094 / 3,894 |
| `blend/factory` | 1,725 / 3,230 | -46.6% | 1,119 / 2,074 | -46.0% | 606 / 1,156 | 574 / 930 |
| `blend/pool` | 46,974 / 57,328 | -18.1% | 42,312 / 49,600 | -14.7% | 4,662 / 7,728 | 4,630 / 7,502 |

## Additional exports (outside both medians)

Byte pairs are **Soro / Rust**. Core counts the eight-byte header and original encoded standard sections. It excludes every custom section including framing and is not a deployment artifact. Deployable = core + custom. Spec is the `contractspecv0` subset of custom. Changes are relative to Rust; positive means larger in Soro.

| Artifact | Deployable | Change | Core | Change | Custom | Spec |
|---|---:|---:|---:|---:|---:|---:|
| `auth` | 465 / 932 | -50.1% | 295 / 544 | -45.8% | 170 / 388 | 138 / 158 |
