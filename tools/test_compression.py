"""Focused controls for the extension-only encoder and RPN recovery."""
import unittest

from compress import encode, expand, mmverify, pack, sha


class CompressionTest(unittest.TestCase):
    def test_nested_sharing(self):
        arity = {"f": 1, "pair": 2}
        child = ["x", "f"]
        subtree = child * 2 + ["pair"]
        proof = subtree * 3 + ["pair", "pair"]
        body = encode(proof, ["x"], arity)
        recovered, operations, saves, recalls = expand(body, ["x"], arity, len(proof))
        self.assertEqual(recovered, proof)
        self.assertEqual((saves, recalls), (2, 3))
        self.assertLess(operations, len(proof))
        with self.assertRaises(ValueError):
            expand(body, ["x"], arity, len(proof) - 1)

    def test_order_and_bad_indices(self):
        proof = ["x", "y", "pair"]
        body = encode(proof, ["x", "y"], {"pair": 2})
        self.assertEqual(expand(body, ["x", "y"], {"pair": 2}, 3)[0], proof)
        self.assertNotEqual(expand(body, ["y", "x"], {"pair": 2}, 3)[0], proof)
        for corrupt in (b"( pair ) AB", b"( pair ) D", b"( pair ) AZF", b"( pair ) U"):
            with self.subTest(corrupt=corrupt), self.assertRaises((mmverify.MMError, ValueError)):
                expand(corrupt, ["x", "y"], {"pair": 2}, 3)

    def test_mismatched_source(self):
        with self.assertRaisesRegex(ValueError, "wrong normal database"):
            pack(b"base", b"base changed", sha(b"base original"), [])


if __name__ == "__main__":
    unittest.main()
