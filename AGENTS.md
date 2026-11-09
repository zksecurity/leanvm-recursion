# LeanVmSecurity agent rules

- Add docstrings to every definition and theorem; keep comments evergreen and typeclass assumptions minimal.
- Use kernel-checked proofs with no new axioms or `sorry` in completed work. The three concrete pinned-guest checks documented in `docs/guest-translation.md` may use `native_decide`; the axiom audit confines their native trust to an exact declaration allowlist.
- Run every `lake` and `lean` command under `systemd-run --user --scope -p MemoryMax=12G --`.
- Use `module` headers and explicit public imports for library modules.
- Use merge-only Git: never rebase or force-push. Work lands on `main` of `zksecurity/leanvm-security`; task branches merge into it.
- Keep one line per Markdown paragraph. Do not add AI attribution or Co-Authored-By trailers.
- Preserve source copyright notices in ported files and maintain `NOTICE`.
