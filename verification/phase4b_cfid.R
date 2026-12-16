# Check C7 (docs/design-phase4b.md, section "C7"): runs cfid's identifiable() on the queries that
# verification/phase4b_cfid.py prepare wrote, and writes one JSON line per query.
#
# Usage: Rscript verification/phase4b_cfid.R OUT/calls.R OUT/cfid.jsonl
#
# The first line holds the versions of cfid and R. Each further line holds the query's id, cfid's
# answer (identifiable, undefined), its printed answer, and the identifying formula as a tree: a
# functional (sumset, terms, or numerator and denominator) or a probability (val, var, do, cond),
# whose variables carry cfid's levels after identifiable() has assigned them (summation variables
# are bound by the innermost sum over the same name and level).

args <- commandArgs(trailingOnly = TRUE)
stopifnot(length(args) == 2L)
suppressPackageStartupMessages(library(cfid))

esc <- function(s) {
  s <- gsub("\\", "\\\\", s, fixed = TRUE)
  s <- gsub("\"", "\\\"", s, fixed = TRUE)
  s <- gsub("\n", "\\n", s, fixed = TRUE)
  gsub("\t", "\\t", s, fixed = TRUE)
}

jcf <- function(v) {
  sub <- v$sub
  subs <- if (length(sub) > 0L) {
    paste(sprintf("\"%s\":%d", names(sub), as.integer(sub)), collapse = ",")
  } else ""
  obs <- if (length(v$obs) > 0L) as.character(as.integer(v$obs)) else "null"
  sprintf("{\"var\":\"%s\",\"obs\":%s,\"sub\":{%s}}", esc(v$var), obs, subs)
}

jlist <- function(l) paste0("[", paste(vapply(l, jcf, character(1L)), collapse = ","), "]")

jnode <- function(x) {
  if (inherits(x, "probability")) {
    val <- if (length(x$val) > 0L) as.character(as.integer(x$val)) else "null"
    sprintf("{\"type\":\"p\",\"val\":%s,\"var\":%s,\"do\":%s,\"cond\":%s}",
            val, jlist(x$var), jlist(x$do), jlist(x$cond))
  } else if (inherits(x, "functional")) {
    terms <- if (!is.null(x$terms)) {
      paste0("[", paste(vapply(x$terms, jnode, character(1L)), collapse = ","), "]")
    } else "null"
    num <- if (is.null(x$numerator)) "null" else jnode(x$numerator)
    den <- if (is.null(x$denominator)) "null" else jnode(x$denominator)
    sprintf("{\"type\":\"f\",\"sumset\":%s,\"terms\":%s,\"num\":%s,\"den\":%s}",
            jlist(x$sumset), terms, num, den)
  } else {
    stop("unexpected formula object")
  }
}

out <- file(args[2], "w")
writeLines(sprintf("{\"cfid\":\"%s\",\"R\":\"%s\"}",
                   as.character(packageVersion("cfid")), esc(R.version.string)), out)

q <- function(id, graph, gamma, delta) {
  r <- tryCatch(identifiable(dag(graph), gamma, delta, data = "interventions"),
                error = function(e) e)
  line <- if (inherits(r, "error")) {
    sprintf("{\"id\":\"%s\",\"error\":\"%s\"}", id, esc(conditionMessage(r)))
  } else {
    formula <- if (isTRUE(r$id)) jnode(r$formula) else "null"
    sprintf("{\"id\":\"%s\",\"identifiable\":%s,\"undefined\":%s,\"printed\":\"%s\",\"formula\":%s}",
            id, tolower(isTRUE(r$id)), tolower(isTRUE(r$undefined)),
            esc(paste(capture.output(print(r)), collapse = "\n")), formula)
  }
  writeLines(line, out)
  cat(id, if (inherits(r, "error")) "ERROR" else if (isTRUE(r$id)) "identifiable" else "not identifiable", "\n")
}

source(args[1])
close(out)
