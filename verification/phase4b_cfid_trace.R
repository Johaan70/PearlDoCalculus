# Check C7 (docs/design-phase4b.md, section "C7"): where cfid accepts or rejects the six named
# queries, and (C8) C7's sample-2 and the same query with gamma rewritten by idcStarM's M,
# traced inside cfid's own code. Nothing of cfid is copied or changed: R's trace()
# prints, at the exit of cfid's internal functions idc_star, id_star, make_cg and dsep, what they
# received and returned. The recorded output is phase4b_cfid_trace_output.txt.
#
# Usage: Rscript verification/phase4b_cfid_trace.R     (cfid installed; a few seconds)
#
# What the calls are, in cfid 0.2.0 (R/algorithms.R, idc_star):
#   * id_star(g, delta) first: the denominator, ID* on the original delta;
#   * make_cg(g, gamma and delta): the merges given gamma and delta, for line 5's numerator;
#   * make_cg(g, gamma's variables without values and delta, union_parents = TRUE): line 4's
#     graph, merged given delta only, a merged vertex keeping the parents of all its copies;
#   * dsep(...): line 4's test for one event of delta, conditioned on the fixed vertices and the
#     rest of delta, in the graph without the edges out of the event's vertex; TRUE moves it;
#   * id_star(g, gamma' and delta'): line 5's numerator, if no event moved.

suppressPackageStartupMessages(library(cfid))
ns <- asNamespace("cfid")
cat("cfid", as.character(packageVersion("cfid")), "\n")

show_conj <- function(x) {
  if (length(x) == 0L) return("(empty)")
  paste(vapply(x, function(v) format(v), character(1L)), collapse = " /\\ ")
}
assign("show_conj", show_conj, envir = globalenv())

invisible(trace("idc_star", where = ns, print = FALSE, tracer = quote(
  cat("  IDC*(gamma =", show_conj(gamma), "| delta =", show_conj(delta), ")\n"))))
invisible(trace("id_star", where = ns, print = FALSE, exit = quote(
  cat("    ID*(", show_conj(gamma), ") identifiable:", returnValue()$id, "\n"))))
invisible(trace("make_cg", where = ns, print = FALSE, exit = quote({
  r <- returnValue()
  cat("    make-cg", if (union_parents) "[line 4: merged given delta only]" else
      "[merged given all its events]", ":", show_conj(gamma), "->", show_conj(r$conjunction), "\n")
})))
invisible(trace("dsep", where = ns, print = FALSE, exit = quote({
  lab <- attr(g, "labels")
  cat("    line 4 d-separation of", show_conj(lab[x]), "from", show_conj(lab[y]), "given",
      show_conj(lab[z]), ":", returnValue(), "\n")
})))

run <- function(name, g, gamma, delta) {
  cat("==", name, "\n")
  r <- identifiable(g, gamma, delta)
  cat("  identifiable():", r$id, if (r$id) format(r$formula) else "", "\n")
}

chain <- dag("V0 -> V1 -> V2 -> V3")
chain03 <- dag("V0 -> V1 -> V2 -> V3; V0 <-> V3")
med3 <- dag("V0 -> V1; V0 -> V2; V1 -> V2; V2 -> V3")
g15 <- dag("V0 -> V1 -> V2; V0 -> V3; V1 -> V3; V2 -> V3; V0 <-> V2; V1 <-> V3")
d11 <- conj(cf("V1", 0, c(V0 = 0)), cf("V2", 0, c(V0 = 0)), cf("V2", 1, c(V0 = 1)))
run("B11, chain", chain, conj(cf("V3", 1, c(V1 = 0))), d11)
run("B11, chain03", chain03, conj(cf("V3", 1, c(V1 = 0))), d11)
run("B10 test run, suspect 1", chain03, conj(cf("V0", 1), cf("V3", 1)),
    conj(cf("V2", 0, c(V0 = 1)), cf("V2", 1, c(V1 = 0))))
run("B10 test run, suspect 2", med3, conj(cf("V1", 1, c(V0 = 0)), cf("V3", 1, c(V0 = 0))),
    conj(cf("V2", 1, c(V0 = 0, V1 = 1)), cf("V2", 0, c(V1 = 0))))
run("B15, (a, b) = (0, 1)", g15, conj(cf("V0", 0)),
    conj(cf("V1", 0, c(V0 = 0)), cf("V2", 0, c(V0 = 0)), cf("V3", 0, c(V0 = 1, V1 = 0))))
run("B15, (a, b) = (1, 0)", g15, conj(cf("V0", 1)),
    conj(cf("V1", 0, c(V0 = 1)), cf("V2", 0, c(V0 = 1)), cf("V3", 0, c(V0 = 0, V1 = 0))))
# C8: C7's sample-2, and the same query with gamma rewritten by M (V3_{v0=1} becomes V3_{v2=0},
# the merge that gamma's V1_{v0=1} = 0 forces, given delta's V2_{v1=0} = 0).
run("C7 sample-2", chain, conj(cf("V1", 0, c(V0 = 1)), cf("V3", 1, c(V0 = 1))),
    conj(cf("V2", 0, c(V1 = 0)), cf("V2", 1, c(V1 = 1))))
run("C7 sample-2, gamma rewritten by M", chain,
    conj(cf("V1", 0, c(V0 = 1)), cf("V3", 1, c(V2 = 0))),
    conj(cf("V2", 0, c(V1 = 0)), cf("V2", 1, c(V1 = 1))))
