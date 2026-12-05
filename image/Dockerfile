# Rocq 9.1.1 with stdpp 1.13.0 and the VsRocq language server.
FROM rocq/rocq-prover:9.1.1

RUN opam update -y \
 && opam install -y rocq-stdpp.1.13.0 vsrocq-language-server.2.5.0 \
 && opam clean -a -c -s --logs

# The image puts opam's binaries on PATH only in login shells; VS Code's
# server does not start one, so set PATH here.
ENV PATH=/home/rocq/.opam/4.14.2+flambda/bin:$PATH
LABEL org.opencontainers.image.source=https://github.com/aalok-thakkar/rocq-roll-student
LABEL org.opencontainers.image.description="Rocq 9.1.1, stdpp 1.13.0 and the VsRocq language server for Rocq & Roll"
