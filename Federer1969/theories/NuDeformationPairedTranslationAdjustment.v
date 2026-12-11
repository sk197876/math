(** Federer (1969), 4.2.26, pp. 429 and 431. Choose the integral
    boundary adjustments for the paired approximants with a
    summable mass cost in both degrees. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal lra ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormDifferentialUP InnerNorm HilbertFormCompactness
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentMassSealed
  CurrentMassBasic IntegralCurrentClassesUP FlatChainsModNuSize
  NonnegativeSum NonnegativeGeometricBound
  NuDeformationApproximationSupportSequence NuDeformationBoundaryAdjustment.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationPairedTranslationAdjustment.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable K : smooth_compact_set hNX U.
Variables nu j : nat.
Local Notation C d := (@current_space R h2 n U hU d).
Local Notation integral d :=
  (@is_integral_current_supported_in R h2 n U hU d K).
Local Notation bd := (@current_boundary R h2 n j U hU).
Local Notation M d := (@CurrentMass.value R h2 n d U hU).
Local Notation Fnu := (@nu_flat_size R h2 n U hU K nu j).
Local Notation q := (@nu_deformation_approximation_error R).

(** Source for [nu_deformation_choose_paired_boundary_adjustments]:
    use the integral decomposition on p. 423 in each term of the
    paired approximation on p. 429. Subtract the integral filling
    before ordinary deformation as in Federer 4.2.26, p. 431. *)
Lemma nu_deformation_choose_paired_boundary_adjustments
    (Rs : nat -> C j.+1) (Qs : nat -> C j) :
  (forall i, integral j.+1 (Rs i)) -> (forall i, integral j (Qs i)) ->
  (forall i, (Fnu (Qs i - bd (Rs i)) <= (q i + q i)%:E)%E) ->
  exists (As : nat -> C j) (Bs : nat -> C j.+1) (Cs : nat -> C j),
    forall i, [ /\ integral j (As i), integral j.+1 (Bs i),
      integral j (Cs i), integral j.+1 (Rs i - Bs i) &
      bd (Rs i - Bs i) = Qs i + As i + Cs i *+ nu /\
      (M j (As i) + M j.+1 (Bs i) <= (q i + q i + q i)%:E)%E ].
Proof.
move=> hR hQ hCross.
have hChoice i : exists (A : C j) (B : C j.+1) (D : C j),
    [ /\ integral j A, integral j.+1 B, integral j D,
      integral j.+1 (Rs i - B) &
      bd (Rs i - B) = Qs i + A + D *+ nu /\
      (M j A + M j.+1 B <= (q i + q i + q i)%:E)%E ].
  have [A [D [B [hA hD hB hRB [eB hM]]]]] :=
    @nu_deformation_boundary_adjustment R h2 n U hU K nu j
      (Rs i) (Qs i) (q i) (hR i) (hQ i)
      (@nu_deformation_approximation_error_positive R i).
  exists A, B, D; split=> //; split=> //.
  have eF : Fnu (bd (Rs i) - Qs i) = Fnu (Qs i - bd (Rs i)) by
    rewrite -[bd (Rs i) - Qs i]opprB
      (@nu_flat_size_opp R h2 n U hU K nu j).
  rewrite eF in hM.
  apply: le_trans (ltW hM) _.
  rewrite EFinD; exact: leeD (hCross i) (lexx _).
have [As hAs] := choice hChoice.
have [Bs hBs] := choice hAs.
have [Cs hCs] := choice hBs.
by exists As, Bs, Cs.
Qed.

(** Source for [nu_deformation_boundary_adjustment_masses_summable]:
    the pair of geometric errors in the supporting ordinary
    approximations for Federer 4.2.26, pp. 429 and 431. *)
Lemma nu_deformation_boundary_adjustment_masses_summable
    (As : nat -> C j) (Bs : nat -> C j.+1) :
  (forall i, (M j (As i) + M j.+1 (Bs i) <=
    (q i + q i + q i)%:E)%E) ->
  (nonnegative_sum setT (fun i => M j (As i)) < +oo)%E /\
  (nonnegative_sum setT (fun i => M j.+1 (Bs i)) < +oo)%E.
Proof.
move=> hM.
pose r := (2^-1 : R).
pose c := (3 * r ^+ 2 : R).
have hr : 0 <= r by rewrite /r invr_ge0 ler0n.
have hr1 : r < 1 by rewrite /r invf_lt1 ?ltr1n.
have hc : 0 <= c by rewrite /c mulr_ge0 ?exprn_ge0 ?ler0n.
have eQ i : q i + q i + q i = c * r ^+ i.
  have e : q i = r ^+ 2 * r ^+ i.
    by rewrite /q /nu_deformation_approximation_error -exprD add2n.
  rewrite e /c; ring.
have hGeom : (nonnegative_sum setT (fun i => (c * r ^+ i)%:E) < +oo)%E.
  exact: le_lt_trans (nonnegative_geometric_bound hc hr hr1) (ltry _).
split; apply: le_lt_trans _ hGeom.
- apply: nonnegative_sum_mono=> i _; rewrite -eQ.
  apply: le_trans _ (hM i).
  by rewrite -[M j (As i)]adde0; apply: leeD; rewrite ?adde0
    ?current_mass_nonnegative.
- apply: nonnegative_sum_mono=> i _; rewrite -eQ.
  apply: le_trans _ (hM i).
  by rewrite -[M j.+1 (Bs i)]add0e; apply: leeD; rewrite ?add0e
    ?current_mass_nonnegative.
Qed.
End NuDeformationPairedTranslationAdjustment.
