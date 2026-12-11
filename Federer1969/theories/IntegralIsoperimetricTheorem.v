(** Federer (1969), 4.2.10, p. 408: the isoperimetric inequality.
    "If T in I_m(R^n) with boundary T = 0, then there exists
    S in I_(m+1)(R^n) with boundary S = T and
    M(S)^(m/(m+1)) <= gamma M(T)."
    The proof is the printed one, from the conclusions (1), (2), (5) and
    (6) of the deformation theorem 4.2.9, p. 406 ([federer_4_2_9_main]):
    "choosing eps so that
    gamma M(T) = eps^m, we find that Q = 0 because boundary T = 0, P = 0
    because M(P) <= eps^m while 4.2.5 shows that M(P) is an integral
    multiple of (2 eps)^m, and M(S) <= eps gamma M(T) = eps^(m+1)".
    When gamma M(T) = 0 no eps > 0 satisfies gamma M(T) = eps^m; the same
    argument with eps = 1 gives P = 0, Q = 0 and M(S) = 0.
    Federer defines the boundary only in positive degree (4.1.7, p. 356),
    and the printed statement has no clause for m = 0; the registered
    statement [isoperimetric_4_2_10_statement] is True in degree 0. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness InnerMetric
  GrassmannAbbreviations EuclideanInnerProduct CurrentDomain CurrentSpaces
  CurrentBoundary CurrentMassSealed CurrentMassBasic CurrentMassFiniteAlgebra
  CurrentZeroMass NormalCurrentsUP IntegralCurrentClassesUP
  IntegralCurrentUnionInclusions PolyhedralCurrentUnion CubicalSkeleton
  RealPower RealPowerNaturalHausdorff PositiveNaturalRootPowers
  ExtendedPositivePower DeformationTheoremStatement DeformationTheoremMain
  DeformationTheorem BoundaryRectifiabilityIsoperimetric
  IntegralIsoperimetricDilation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IsoperimetricTheorem.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation FullX := (fun _ : X => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation M j := (@CurrentMass.value R h2 n j FullX hFullX).

(** Source for [isoperimetric_scale_choice]: supporting lemma; for
    c >= 0 and m > 0 there is eps > 0 with c <= eps^m and
    real_power (c eps) (m/(m+1)) <= c: eps = c^(1/m) if c > 0, so that
    c eps = eps^(m+1) and (eps^(m+1))^(m/(m+1)) = eps^m = c, and eps = 1
    if c = 0.  Federer 4.2.10, p. 408: "choosing eps so that
    gamma M(T) = eps^m ... M(S) <= eps gamma M(T) = eps^(m+1) =
    [gamma M(T)]^((m+1)/m)". *)
Lemma isoperimetric_scale_choice (c : R) (j : nat) : 0 <= c ->
  exists eps : R, [/\ 0 < eps, c <= eps ^+ j.+1 &
    real_power (c * eps) (j.+1%:R / j.+2%:R) <= c].
Proof.
move=> hc.
have hp : 0 < (j.+1%:R / j.+2%:R : R) by rewrite divr_gt0 ?ltr0n.
have [hcpos|hcle] := ltrP 0 c; last first.
  have -> : c = 0 by apply/eqP; rewrite eq_le hcle hc.
  exists 1; split=> //; first by rewrite expr1n.
  by rewrite mul0r real_power_zero_base // gt_eqF.
pose eps := real_power c (j.+1%:R)^-1.
have heps : 0 < eps := real_power_strictly_positive _ hcpos.
have hm := @positive_natural_root_power R c j.+1 hc (ltn0Sn j).
exists eps; split=> //; first by rewrite hm.
have -> : c * eps = real_power eps j.+2%:R.
  by rewrite real_power_natural_exponent ?(ltW heps) // exprS mulrC hm.
rewrite real_power_positive_iterate ?(ltW heps) ?ltr0n //.
rewrite mulrCA divff ?mulr1 ?pnatr_eq0 //.
by rewrite real_power_natural_exponent ?(ltW heps) // hm.
Qed.

(** Source for [federer_4_2_10_of_deformation_main]: Federer 4.2.10,
    p. 408, the isoperimetric inequality "If T in I_m(R^n) with
    boundary T = 0, then there exists S in I_(m+1)(R^n) with
    boundary S = T and M(S)^(m/(m+1)) <= gamma M(T)", with
    gamma = 2 n^(2m+2), derived as printed from the conclusions (1)-(7)
    of the deformation theorem 4.2.9, p. 406, in the same degree m
    (supporting theorem; [federer_4_2_10] discharges the premise). *)
Theorem federer_4_2_10_of_deformation_main (m : nat) :
  deformation_theorem_4_2_9_main_statement h2 n m ->
  isoperimetric_4_2_10_statement h2 n m.
Proof.
case: m=> [_|j hDef]; first exact: Logic.I.
move=> hU T hI hB.
have e : hU = hFullX := Prop_irrelevance _ _.
subst hU.
have hN := integral_current_is_normal hI.
have [a [ha0 hTa]] :=
  current_finite_mass_value (normal_current_is_flat_finite_mass hN).2.
pose g : R := @deformation_theorem_constant R n j.+1.
have hg0 : 0 <= g by rewrite /g /deformation_theorem_constant
  mulr_ge0 ?exprn_ge0 ?ler0n.
have [eps [heps hceps hroot]] :=
  isoperimetric_scale_choice j (mulr_ge0 hg0 ha0).
have [P [Q [S hC]]] := hDef hFullX T eps hN heps.
case: hC=> [[hPN hQN hSN] hdec [hmP _ hmQ hmS] _ [hsP hsBP _] hint _].
have [hPI _ hSI] := hint hI.
have hBM : M j (@current_boundary R h2 n j FullX hFullX T) = 0.
  by rewrite hB current_mass_zero.
rewrite hBM mul0e adde0 mule0 in hmP hmQ.
have hx : 0 < (eps ^+ j.+1)^-1 by rewrite invr_gt0 exprn_gt0.
have hxS : 0 < (eps ^+ j.+2)^-1 by rewrite invr_gt0 exprn_gt0.
have [q [hq0 hQq]] :=
  current_finite_mass_value (normal_current_is_flat_finite_mass hQN).2.
have hQ0 : Q = 0.
  apply: current_zero_mass; rewrite hQq; congr (_%:E).
  rewrite hQq -EFinM lee_fin pmulr_lle0 // in hmQ.
  by apply/eqP; rewrite eq_le hmQ hq0.
have [b [hb0 hPb]] :=
  current_finite_mass_value (normal_current_is_flat_finite_mass hPN).2.
have hP0 : P = 0.
  apply: (isoperimetric_dilated_skeleton_gap heps
    (integral_polyhedral_current_is_integral hPI) hsP hsBP).
  rewrite hPb hTa -!EFinM lee_fin mulrA ler_pM2r // in hmP.
  have hb := le_trans hmP hceps.
  rewrite hPb lte_fin exprMn.
  have h1 : 1 <= (2 : R) ^+ j by apply: exprn_ege1; rewrite ler1n.
  have h2e : 0 < eps ^+ j.+1 := exprn_gt0 _ heps.
  rewrite exprS; move: (2 ^+ j : R) (eps ^+ j.+1) h1 h2e hb.
  by move=> t u h1 h2e hb; clear -h1 h2e hb; nra.
have [s [hs0 hSs]] :=
  current_finite_mass_value (normal_current_is_flat_finite_mass hSN).2.
exists S; split=> //; split.
  by rewrite hdec hP0 hQ0 !add0r.
rewrite hSs hTa /extended_positive_power -EFinM lee_fin.
apply: le_trans hroot.
apply: real_power_monotone=> //; last by rewrite divr_gt0 ?ltr0n.
rewrite hSs hTa -!EFinM lee_fin in hmS.
have hxy : g * (a * (eps ^+ j.+1)^-1) = g * a * eps * (eps ^+ j.+2)^-1.
  rewrite [eps ^+ j.+2]exprS invfM !mulrA mulfK //.
  by rewrite gt_eqF.
by rewrite hxy ler_pM2r in hmS.
Qed.

(** Source for [federer_4_2_10]: Federer 4.2.10, p. 408, direct
    formalisation: "If T in I_m(R^n) with boundary T = 0, then there
    exists S in I_(m+1)(R^n) with boundary S = T and
    M(S)^(m/(m+1)) <= gamma M(T)", gamma = 2 n^(2m+2) of 4.2.9, p. 406;
    the registered statement [isoperimetric_4_2_10_statement], for every
    degree m (trivial for m = 0). *)
Theorem federer_4_2_10 (m : nat) : isoperimetric_4_2_10_statement h2 n m.
Proof.
exact: federer_4_2_10_of_deformation_main (@federer_4_2_9_main R h2 n m).
Qed.

End IsoperimetricTheorem.
