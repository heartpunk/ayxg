# AYXG native artifact format v1

One DAG-CBOR value stores an indexed AYXG artifact. CAR containers may address a
whole value or split it into independently addressed pages under an enclosing
schema. References within an artifact use local integer offsets.

    ["ayxg-cbor-v1", ops, sorts, shapes, names, nodes, roots, payload]

* `ops` contains the distinct node operator strings.
* `sorts` contains distinct sort tuples. The forms are `[0]` for Bool,
  `[1,width]` for BV, `[2,indexWidth,valueWidth]` for arrays,
  `[3,exponentBits,significandBits]` for floats and `[4]` for rounding modes.
  Dimension values follow AYXG validity rules. Tuples sort lexicographically by
  mathematical integer value, independent of encoding length.
* `shapes` contains the distinct sorted key lists of all objects inside payload
  and node extras. The reserved expression reference bypasses this table.
* `names` contains each node's explicit string name and every string-valued
  name in an object with exactly the keys `name` and `sort` in payload or extras.
* `ops`, `names`, each shape, and the list of shapes sort lexicographically by
  Unicode scalar value, with a proper prefix before the longer sequence.
  Text preserves its original code points.
* Each node is `[opIndex,sortIndex,[childIndex,...]]` followed by a fourth,
  packed extras object if the node has fields beyond `op`, `sort` and `args`.
  Child indices point strictly backward. All tables use zero-based indices.
* `roots` contains node indices, in original order, including repeated roots.
  A payload reference selects an entry in this table. Indexed document encoding
  preserves unused nodes and roots as well as sharing and insertion order of
  node and root records. Encoding typed payloads visits map keys in sorted
  order and preserves list order before assigning node/root IDs.

A packed list is `[0,...values]`. A packed object is
`[shapeIndex+1,...values]`, with one recursively packed value per key.
The sole-key object `{"$expr": rootIndex}` maps to `[-1,rootIndex]`. An object
containing other keys alongside the reserved key is invalid in the AYXG
envelope. Any scalar string in the names table maps to `[-2,nameIndex]`.
Native null, bool, finite float, bytes and other strings are unchanged.
Integers from −2⁶⁴ through 2⁶⁴−1 use the ordinary DAG-CBOR integer
representation. Larger magnitudes use `[-3,sign,magnitude]`, where the sign
is integer zero for positive and one for negative, and the magnitude is a
minimal, big-endian byte string. The convention also covers sort dimensions.
All marker values are unambiguous because source arrays carry tag zero.

Use the flake's `car-python` environment or the Bazel target `//:cbor_codec`.
`ayxg.cbor_codec.dumps/loads` work directly on typed Python payloads.
`encode_document/decode_document` work on indexed AYXG DAG documents.
`pack_document/unpack_document` use the corresponding IPLD values in memory.
Both existing dense and sparse WRUH update representations retain their
original schema identifiers, declarations, assignment order and presence.

In Lean, `CborArtifact.Artifact.pack` preserves the indices of an existing
artifact, including unused nodes and repeated root slots. `Artifact.ofRoots`
builds the DAG from typed expressions. Its payload can refer to the supplied
roots with single-field maps such as `{"$expr": 0}`. `Artifact.encode` returns
the bytes of one block. To write an archive, compute its binary CID with
`Car.dagCborCid` and pass the CID and bytes to the emitter in `Car.writeFile`.
