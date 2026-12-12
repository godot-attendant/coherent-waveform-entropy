"""Negative controls for the numerical transcript reader. Standard library only."""
import copy
import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from check_examples import DATA, table, symbols

class TranscriptTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.blocks=json.loads((DATA/"intervals.json").read_text(encoding="utf8"))
        cls.nodes=json.loads((DATA/"intercept8.json").read_text(encoding="utf8"))
        with redirect_stdout(io.StringIO()):
            cls.intercepts=table(DATA)

    def reject(self,source,path,update):
        bad=copy.deepcopy(source)
        update(bad)
        with tempfile.TemporaryDirectory() as tmp:
            folder=Path(tmp)
            (folder/path).write_text(json.dumps(bad),encoding="utf8")
            with redirect_stdout(io.StringIO()), self.assertRaises((AssertionError,ValueError,KeyError)):
                if path=="intervals.json":
                    table(folder)
                else:
                    symbols(folder,8,*self.intercepts)

    def test_block_changes(self):
        for change in (
            lambda x: x.update(step="11/21"),
            lambda x: x.update(precision=53),
            lambda x: x["records"][0]["S"].reverse(),
            lambda x: x["records"][1]["blocks"]["T0"].update(multiplicity=1),
            lambda x: x["records"][2]["blocks"].pop("S+1"),
            lambda x: x["records"][6]["blocks"]["S-1"].update(orth_upper="0"),
            lambda x: x["records"][7]["blocks"]["S+1"].update(resid2=str(2**280)),
            lambda x: x["rates"][7]["per_step"].pop(),
            lambda x: x["rates"][9]["per_time"].reverse(),
        ):
            with self.subTest(line=change.__code__.co_firstlineno):
                self.reject(self.blocks,"intervals.json",change)

    def test_symbol_changes(self):
        for change in (
            lambda x: x.update(precision=64),
            lambda x: x.update(truncation=3),
            lambda x: x.update(quad_error=["0","0"]),
            lambda x: x["mean_half_symbol_bits"].pop(),
            lambda x: x["mean_half_symbol_bits"].reverse(),
            lambda x: x["b"].reverse(),
            lambda x: x["blocks"][55].update(j=56),
            lambda x: x["blocks"][111].update(residual_upper="1"),
        ):
            with self.subTest(line=change.__code__.co_firstlineno):
                self.reject(self.nodes,"intercept8.json",change)

if __name__=="__main__":
    unittest.main()
