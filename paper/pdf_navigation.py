"""Optional navigation for a local pdfLaTeX build without hyperref.

Run after the last TeX pass. Only metadata, outline and annotations change.
On a full TeX installation hyperref already supplies the navigation.
"""
from pathlib import Path
import argparse
import re
import pymupdf as pdf

ROOT = Path(__file__).resolve().parent
TITLE = 'Absolute, Finite-Size, and Asymptotic Bounds for Best Fit Bin Packing in Random Order'


def add_navigation(job):
    aux = (ROOT / f'{job}.aux').read_text(encoding='utf-8')
    bib = (ROOT / f'{job}.bbl').read_text(encoding='utf-8')
    with pdf.open(ROOT / f'{job}.pdf') as doc:
        if doc.get_toc() or any(page.get_links() for page in doc):
            print('The PDF already contains navigation; no changes made.')
            return
        toc = []
        pages = {}
        for kind, number, title, p in re.findall(
                r'\\contentsline \{(section|subsection)\}\{\\numberline \{([^}]+)\}([^{}]+)\}\{(\d+)\}', aux):
            toc.append([1 if kind == 'section' else 2, number + '  ' + title, int(p)])
            pages['section', number] = int(p) - 1
        for number, p, kind in re.findall(
                r'\\newlabel\{[^}]+\}\{\{([^}]+)\}\{(\d+)\}\{[^}]*\}\{(equation|figure|table|theorem)\.', aux):
            pages[kind, number] = int(p) - 1
        for title in ('Verification and AI assistance', 'References'):
            found = [(page.number, box) for page in doc for box in page.search_for(title)]
            if found:
                i, box = found[-1]
                toc.append([1, title, i + 1, max(0, box.y0 - 30)])
        assert toc and all(1 <= t[2] <= len(doc) for t in toc)
        doc.set_toc(toc, collapse=1)
        doc.set_metadata({**doc.metadata, 'title': TITLE, 'author': 'Sihan Shen',
                          'subject': 'Random-order bin packing. Bounds for Best Fit.'})
        names = {'Lemma': 'theorem', 'Theorem': 'theorem', 'Proposition': 'theorem', 'Conjecture': 'theorem',
                 'Appendix': 'section', 'Section': 'section', 'Figure': 'figure', 'Table': 'table'}
        urls = re.findall(r'\\href\{(https://[^}]+)\}\{([^}]+)\}', bib)
        for page in doc:
            previous = ''
            for word in page.get_text('words'):
                value = word[4].rstrip('.,;:')
                kind = names.get(previous)
                if re.fullmatch(r'\((?:[A-G]|\d+)\.\d+\)', value):
                    value, kind = value[1:-1], 'equation'
                target = pages.get((kind, value))
                if target is not None and target != page.number:
                    page.insert_link({'kind': pdf.LINK_GOTO, 'from': pdf.Rect(word[:4]),
                                      'page': target, 'to': pdf.Point(0, 0)})
                previous = word[4]
            for url, marker in urls:
                for box in page.search_for(marker.replace(r'\_', '_')):
                    page.insert_link({'kind': pdf.LINK_URI, 'from': box, 'uri': url})
        doc.saveIncr()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('job', nargs='?', choices=('main',), default='main')
    add_navigation(parser.parse_args().job)
