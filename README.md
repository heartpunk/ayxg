# ayxg

A symbolic transition system library with Python and Lean implementations and tested execution correspondence.

Store indexed artifacts as [DAG-CBOR](notes/cbor-v1.md) with
`ayxg.cbor_codec.dumps` and `loads`. In Lean, `Ayxg.Storage.Car.foldFile`
streams and verifies CAR blocks using Rust's `rs-car`.
`Ayxg.Storage.CborArtifact.unpack` and `Artifact.readRoots` recover the typed
expressions in their declaration context.

From the checkout, `PYTHONPATH=python nix shell .#car-python -c python`
opens Python with the codec dependencies. The `ci` shell supplies the independent
Python CAR reader and the Cargo sources used by the Lean build.

For Lean, use `Ayxg.LTS.QfAbv.SymbolicTransitionSystem C Γ E`.

`QFAbvStep Γ` is a guarded transition within the state context `Γ`.
`QFAbvAdapter Γin Γout` is a separate guarded transformer between state
contexts; use it for entry and exit interfaces. Both have composition that
substitutes earlier updates into later guards. Python provides the same
distinction as `QFAbvStep` and `QFAbvAdapter`.

ayxg models give a few useful affordances:

- you can backwards slice and compose to get an smt-lib translation of any straight line execution path of the binary
- you can prove over 'em in lean, as there's a lean embedding
- the lean embedding has a region algebra a la [henzinger et al](https://doi.org/10.1145/1042038.1042039) if ur into that
