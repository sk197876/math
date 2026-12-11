(** Federer (1969), 4.1.28, p. 385, proof
    of (1) to (3): each positive-dimensional
    integral polyhedral current is represented exactly
    by one unsigned compact source in R^m.
    Integer multiplicities are repeated simplex terms;
    signs are absorbed into their orientations before gluing. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces PolyhedralCurrentGenerators PolyhedralCurrentAlgebra
  PositiveSimplexSums UnsignedCurrentChartUP UnsignedCurrentChartAmbient
  UnsignedCurrentChartZero UnsignedCurrentChartAdd SimplexClosedCubeChart.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IntegralPolyhedralUnsignedChart.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Variable U : set (R_n R n).
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Variable K : smooth_compact_set
  (inner_norm_real_norm (@euclidean_inner_productP R n)) U.
Hypothesis hM : (0<m)%N.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation Gen := (@polyhedral_simplex_generators R h2 n m U hU K).
Local Notation AmbientChart := (@is_ambient_unsigned_current_chart R h2 n m U hU).

(** Source for [finite_simplex_sum_ambient_unsigned_chart]:
    finitely many original oriented cubes can be
    combined in the same R^m, Federer 4.1.28,
    p. 385. Every term retains its full original
    hull in K; the empty family represents zero. *)
Lemma finite_simplex_sum_ambient_unsigned_chart (s : seq C) :
  (forall P, P \in s -> Gen P) -> AmbientChart (\sum_(P <- s) P).
Proof.
elim: s=> [|P s ih] hTerms.
- rewrite big_nil; exact: (@ambient_unsigned_current_chart_zero R h2 n m U hU).
- have hP : Gen P.
    apply: (@hTerms P); by rewrite in_cons eqxx.
  have [v [hHull hValue]] := hP.
  have hChartP : AmbientChart P.
    apply: (@ambient_unsigned_current_chart_congruence R h2 n m U hU
      (@open_oriented_simplex_current R h2 n m U hU v) P hValue).
    exact: (@simplex_ambient_unsigned_chart_exists R h2 n m U hU K v hHull).
  have hTail : forall Q, Q \in s -> Gen Q.
    move=> Q hQ; apply: (@hTerms Q); by rewrite in_cons hQ orbT.
  rewrite big_cons.
  exact: (@ambient_unsigned_current_chart_add R h2 n m U hU
    P (\sum_(Q <- s) Q) hM hChartP (ih hTail)).
Qed.

(** Source for [integral_polyhedral_ambient_unsigned_chart_exists]:
    exact one-chart representation of the integral
    polyhedral approximants used in 4.1.28, p. 385.
    The dimension condition m>0 is retained precisely
    where reversing orientations and separating sources require it. *)
Theorem integral_polyhedral_ambient_unsigned_chart_exists (P : C) :
  @integral_polyhedral_current_class R h2 n m U hU K P -> AmbientChart P.
Proof.
move=> hP.
have [s [hTerms hSum]] := @integral_polyhedral_positive_simplex_sum_exists
  R h2 n m U hU K P hM hP.
apply: (@ambient_unsigned_current_chart_congruence R h2 n m U hU
  (\sum_(Q <- s) Q) P hSum).
exact: finite_simplex_sum_ambient_unsigned_chart hTerms.
Qed.

(** Source for [integral_polyhedral_unsigned_chart_exists]:
    the original open-source chart of each integral
    polyhedral approximant in the proof of 4.1.28(3),
    p. 385. No convexity, nonzero-current, nondegeneracy
    or nonempty-domain assumption is added. *)
Theorem integral_polyhedral_unsigned_chart_exists (P : C) :
  @integral_polyhedral_current_class R h2 n m U hU K P ->
  @is_unsigned_current_chart R h2 n m U hU P.
Proof.
move=> hP; apply: ambient_unsigned_current_chart_original.
exact: integral_polyhedral_ambient_unsigned_chart_exists hP.
Qed.
End IntegralPolyhedralUnsignedChart.
