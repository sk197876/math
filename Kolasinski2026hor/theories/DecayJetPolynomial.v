(** Kolasiński, Lemma 10.5, equation (jet-rate).
    The limiting differentials are symmetric and are the
    actual differentials at the origin of the Taylor polynomial. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals fingroup perm ring topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP Hom Bilinear NormDifferentialUP NormRegularity
  ContinuousMultilinearSealed ContinuousMultilinearNorm ContinuousMultilinearEvaluationBound
  FiniteArgumentPermutation NormHigherDifferentialUP NormHigherDifferentialSymmetry
  NormHigherDifferentialRadialIdentification NormTaylorRemainderBound NormLittleOPower
  PolynomialFunctions PolynomialRepresentations FiniteInnerPolynomialSmoothness.
From MK2 Require Import ComparisonDyadicPolynomial.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetPolynomial.
Variables (R : realType) (m l q : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R l).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm JP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GY := (inner_norm_real_norm JP).
Local Notation Z j := (@ContinuousMultilinear.space R j X Y NX NY GX GY).
Local Notation ev j := (@ContinuousMultilinear.evaluation R j X Y NX NY GX GY).
Local Notation ZN j := (@ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation laws j := (@ContinuousMultilinear.laws R j X Y NX NY GX GY).
Local Notation evs := (fun j => ev j).
Local Notation norms := (fun j => ZN j).
Local Notation spaces := (fun j => Z j).
Local Notation all_laws := (fun j => laws j).
Variables (U : R -> set X) (v : R -> X -> Y) (F : R -> forall j, Z j).
Variables (r1 : R) (L : forall j, Z j).

Theorem mk2_10_5_polynomial_of_limiting_jets :
  0 < r1 ->
  (forall j s, (j <= q)%N -> 0 < s < r1 ->
    has_norm_higher_differential NX evs norms (U s) (v s) j 0 (F s j)) ->
  (forall j, (j <= q)%N -> forall e, 0 < e -> exists d, 0 < d /\
    forall s, 0 < s < d -> ZN j (F s j-L j) < e) ->
  exists P : PolynomialFunction X Y,
    (polynomial_degree P <= q)%N /\
    (forall x, P x = norm_taylor_value evs (fun j (_ : X) => L j) 0 x q) /\
    forall j, (j <= q)%N -> has_norm_higher_differential NX evs norms setT P j 0 (L j).
Proof.
move=> r10 actual convergence.
have symmetric j : (j <= q)%N -> forall (sigma : 'S_j) u,
    ev j (finite_argument_permutation sigma u) (L j)=ev j u (L j).
  move=> jq sigma u.
  pose A := ev j (finite_argument_permutation sigma u).
  pose B := ev j u.
  have [C [C0 cap_A]] := @continuous_multilinear_evaluation_bounded R j X Y (Z j) NX NY GX
    (ev j) (ZN j) (laws j) (finite_argument_permutation sigma u).
  have [D [D0 cap_B]] := @continuous_multilinear_evaluation_bounded R j X Y (Z j) NX NY GX
    (ev j) (ZN j) (laws j) u.
  pose E := C+D+1.
  have CD0 := addr_ge0 C0 D0.
  have E0 : 0 < E.
    apply: (lt_le_trans (@ltr01 R)).
    by rewrite /E addrC lerDl.
  apply/eqP; rewrite -subr_eq0 -(inner_norm_eq0 JP).
  have nonneg := inner_norm_nonnegative JP (A (L j)-B (L j)).
  rewrite eq_le nonneg andbT.
  case: leP=> // positive.
  exfalso.
  have [d [d0 close]] := convergence j jq (NY (A (L j)-B (L j))/E) (divr_gt0 positive E0).
  pose s := Num.min r1 d / 2.
  have dmin : 0 < Num.min r1 d by rewrite lt_min r10 d0.
  have s0 : 0 < s by rewrite /s divr_gt0 ?ltr0n.
  have s_min : s < Num.min r1 d.
    by rewrite /s ltr_pdivrMr ?ltr0n // -[ltLHS]mulr1 ltr_pM2l ?ltr1n.
  have sr : 0 < s < r1.
    rewrite s0; apply: lt_le_trans s_min _.
    by rewrite ge_min lexx.
  have sd : 0 < s < d.
    rewrite s0; apply: lt_le_trans s_min _.
    by rewrite ge_min lexx orbT.
  have same := @norm_higher_differential_symmetric R X Y NX NY GX GY spaces evs norms all_laws
    (U s) (v s) j 0 (F s j) (actual j s jq sr) sigma u.
  have shift : A (L j)-B (L j)=A (L j-F s j)-B (L j-F s j).
    rewrite (linB (hom_linear A)) (linB (hom_linear B)).
    change (A (L j)-B (L j)=A (L j)-A (F s j)-(B (L j)-B (F s j))).
    have -> : A (F s j)=B (F s j) := same.
    by rewrite opprB addrA subrK.
  pose dF := ZN j (F s j-L j).
  have zn := continuous_multilinear_norm_is_norm GY (laws j).
  have dF0 : 0 <= dF := real_seminorm_nonnegative zn.1 _.
  have both : NY (A (L j)-B (L j)) <= (C+D)*dF.
    rewrite shift.
    apply: le_trans (inner_norm_triangle JP (A (L j-F s j)) (-B (L j-F s j))) _.
    rewrite inner_normN mulrDl /dF -(real_seminorm_subtract zn.1 (L j) (F s j)).
    exact: lerD (cap_A _) (cap_B _).
  have E_bound : (C+D)*dF <= E*dF.
    apply: (@ler_wpM2r R dF dF0); by rewrite /E lerDl ler01.
  have strict := close s sd.
  have less : E*dF < NY (A (L j)-B (L j)).
    rewrite mulrC -ltr_pdivlMr //; exact: strict.
  by move: (le_lt_trans (le_trans both E_bound) less); rewrite ltxx.
have [P [degree formula]] :=
  @mk2_10_13_comparison_jet_polynomial R X Y NX NY spaces evs norms all_laws q L symmetric.
exists P; split; first exact degree.
split; first exact formula.
have interior x : setT x -> norm_domain_interior NX setT x.
  by move=> _; exists 1; split; first exact: ltr01.
have smooth := @finite_inner_polynomial_smooth R X Y _ IP NY GY
  m (@coordinate_basis R m) (@coordinate_basisP R m)
  spaces evs norms all_laws setT interior P.
apply: (@norm_higher_differential_from_radial_expansion R X Y NX NY GX GY spaces evs norms all_laws
  setT P q 0 L Logic.I (smooth q) symmetric).
move=> x e e0.
exists 1; split; first exact: ltr01.
move=> t _; rewrite add0r formula subrr inner_norm0.
exact: (mulr_ge0 (ltW e0) (exprn_ge0 _ (normr_ge0 t))).
Qed.

End DecayJetPolynomial.
