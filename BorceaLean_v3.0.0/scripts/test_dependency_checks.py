#!/usr/bin/env python3
"""Negative tests on temporary files, never the project sources."""
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from check_dependencies import graph

class BoundaryTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.folder = self.root / "Borcea"
        self.folder.mkdir()
        (self.root/"Borcea.lean").write_text("import Borcea.Proofs\n")
        self.put("MainDefinitions","import Mathlib.Analysis.Complex.Basic\n")
        self.put("MainStatements","import Borcea.MainDefinitions\n")
        self.put("Proofs","import Borcea.MainStatements\n")
        graph(self.root)

    def put(self,module,source):
        (self.folder/(module+".lean")).write_text(source)

    def reject(self,module,source):
        self.put(module,source)
        with self.assertRaises(ValueError):
            graph(self.root)

    def test_proof_in_definition(self):
        self.reject("MainDefinitions","import Borcea.Proofs\n")

    def test_statement_depends_on_proof(self):
        self.reject("MainStatements","import Borcea.MainDefinitions\nimport Borcea.Proofs\n")

    def test_indented_import(self):
        self.reject("MainStatements","import Borcea.MainDefinitions\n  import Borcea.Proofs\n")

    def test_public_import(self):
        self.reject("MainDefinitions","public import Borcea.Proofs\n")

    def test_extra_mathlib_import(self):
        self.reject("MainStatements","import Borcea.MainDefinitions\nimport Mathlib.Data.Real.Basic\n")

    def test_placeholder(self):
        for token in ("sorry", "admit"):
            self.reject("Proofs","import Borcea.MainStatements\nexample : False := by "+token+"\n")

    def test_harmless_comment(self):
        self.put("Proofs","import Borcea.MainStatements\n/- admit -/\n-- sorry\n")
        graph(self.root)

    def test_nested_module(self):
        (self.folder/"sub").mkdir()
        self.reject("sub/Extra","")

    def test_unreachable_file(self):
        self.reject("Unrelated","")

    def test_missing_import(self):
        self.reject("Proofs","import Borcea.Missing\n")

    def test_cycle(self):
        self.reject("Proofs","import Borcea.Proofs\n")

    def test_extra_assumption(self):
        self.reject("Proofs","import Borcea.MainStatements\naxiom shortcut : False\n")

    def test_compiler_reduction(self):
        self.reject("Proofs","import Borcea.MainStatements\nexample : True := by native_decide\n")

if __name__ == "__main__":
    unittest.main()
