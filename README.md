# ayxg

A symbolic transition system library with Python and Lean implementations and tested execution correspondence.

Declare a model once and generate its Python and Lean types for the same
[DAG-CBOR format](notes/cbor-v1.md). The schema gives the named fields,
variant tags, container types, and expression sorts. See the shared
[example schema](tests/car/schema.json).

```sh
PYTHONPATH=python python -m ayxg.schema_codegen model.json \
  --python model.py --lean Model.lean
```

Python's `ayxg.model_schema.load(path, Record)` returns the generated record.
Use `dump(record, path)` to write it. Lean's `ModelSchema.readFile` returns the
generated type under a supplied declaration context. For a model that stores
its declarations, `readContextual` returns both the context and its typed
record. The generated codecs manage expression roots and preserve sharing.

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
