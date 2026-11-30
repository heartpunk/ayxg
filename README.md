# ayxg

A symbolic transition system library with Python and Lean implementations and tested execution correspondence.

Declare the model as ordinary Lean structures and inductives with
`deriving Schema`. The derivation provides the codec and its named layout for
the same [DAG-CBOR format](notes/cbor-v1.md). See the [native Lean model](tests/car/CarSchema.lean).

Lean's `ModelSchema.readFile` returns the declared type under a supplied
context. For a model that stores its declarations, `readContextual` returns
the context and its typed record. The codec manages expression roots and sharing.

Python can use [the lean.py bridge](tests/car/SchemaBridge.lean) to bind the
model in memory from that layout.

```python
from ayxg import model_schema
from lean_py import LeanLibrary
import json

bridge = LeanLibrary(library_path, "SchemaBridge")
schema = model_schema.bind_lean(
    bridge.describe_model(None),
    describe_at=lambda decls: bridge.describe_model_at(json.dumps(decls, ensure_ascii=False)),
)
record = model_schema.load(path, schema.root)
model_schema.dump(record, output_path)
```

The contextual binding checks the Lean layout at the saved declaration
context. It resolves named expression references to their scoped positions
and returns positional references on read.

The optional `python-bridge` Nix shell builds the example shared library with
`ayxg-build-schema-bridge` and supplies the pinned Python interpreter in
`AYXG_LEANPY_PYTHON`. The library is under `.lake/schema-bridge/.lake/build/lib`.

`Ayxg.Storage.Car` handles ordered CARv1 writing and verified archive
streaming through Rust's `rs-car`. The JSON artifact interface is available
through `ayxg.codec.dumps` and `loads`.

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
