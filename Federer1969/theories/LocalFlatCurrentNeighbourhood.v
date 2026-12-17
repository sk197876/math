(** Federer (1969), 4.3.16, pp. 455–456. The original residual
    and filling describe a local flat neighbourhood in any open
    domain. The size of a witness is its sum of masses. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentBoundary CurrentBoundarySupport CurrentBoundarySquared
  CurrentSupportLinearUnion CurrentSupportExtensionality CurrentMassSealed
  CurrentMassBasic CurrentMassFiniteAlgebra CurrentVariationSubadditive
  CurrentSliceFlatLength IntegralCurrentClassesUP IntegralCurrentUnionGroups
  IntegralCurrentUnionInclusions TopologicalGroupUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LocalFlatCurrentNeighbourhood.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C d := (@current_space R h2 n U hU d).
Local Notation M d := (@CurrentMass.value R h2 n d U hU).
Local Notation Spt d := (@current_support R h2 n U hU d).
Local Notation Rect d := (@is_rectifiable_current R h2 n U hU d).
Local Notation bd d := (@current_boundary R h2 n d U hU).

(** Source for [local_flat_current_near]: the neighbourhood indexed by
    [W] and [delta] in Federer 4.3.16, pp. 455–456. The original current
    support is relative to [U]. *)
Definition local_flat_current_near (W : set XT) (delta : R) (T : C m) : Prop :=
  exists (A : C m) (B : C m.+1),
    Rect m A /\ Rect m.+1 B /\ (M m A + M m.+1 B < delta%:E)%E /\
    Spt m (T - A - bd m B) `<=` ~` W.

(** Source for [local_flat_current_near_mono]: shrinking the test
    region or increasing the mass threshold in Federer 4.3.16,
    pp. 455–456, retains the same decomposition. *)
Lemma local_flat_current_near_mono (W V : set XT) (delta eta : R) (T : C m) :
  V `<=` W -> delta <= eta ->
  local_flat_current_near W delta T -> local_flat_current_near V eta T.
Proof.
move=> hVW hde [A [B [hA [hB [hM hSupp]]]]].
exists A, B; split=> //; split=> //; split.
- apply: lt_le_trans hM _.
  by rewrite lee_fin.
- move=> x hx hxV; exact: hSupp x hx (hVW x hxV).
Qed.

(** Source for [local_flat_current_near_zero]: the zero residual
    and filling in Federer 4.3.16, p. 455. *)
Lemma local_flat_current_near_zero W delta :
  0 < delta -> local_flat_current_near W delta (0 : C m).
Proof.
move=> hd; exists 0, 0; split.
- exact: (subgroup_unit (@rectifiable_current_union_subgroup R h2 n m U hU)).
split.
- exact: (subgroup_unit (@rectifiable_current_union_subgroup R h2 n m.+1 U hU)).
split.
- by rewrite !current_mass_zero adde0 lte_fin.
rewrite (linear0 (hom_as_linear (bd m))) ?subr0.
move=> x hx _; exact: ((@current_empty_support_iff_zero R h2 n m U hU 0).2 erefl x hx).
Qed.

(** Source for [local_flat_current_near_add]: add the two witnesses
    in the neighbourhood of Federer 4.3.16, p. 455, with the mass
    inequality of 4.1.7, p. 358. *)
Lemma local_flat_current_near_add W delta eta (T S : C m) :
  local_flat_current_near W delta T -> local_flat_current_near W eta S ->
  local_flat_current_near W (delta + eta) (T + S).
Proof.
move=> [A [B [hA [hB [hM hSupp]]]]] [D [E [hD [hE [hN hSupp']]]]].
exists (A + D), (B + E); split.
- exact: (subgroup_mul (@rectifiable_current_union_subgroup R h2 n m U hU)) hA hD.
split.
- exact: (subgroup_mul (@rectifiable_current_union_subgroup R h2 n m.+1 U hU)) hB hE.
split.
- have hR := @current_mass_subadditive R h2 n m U hU A D.
  have hF := @current_mass_subadditive R h2 n m.+1 U hU B E.
  apply: le_lt_trans (leeD hR hF) _.
  rewrite addeACA EFinD.
  exact: lteD hM hN.
have e : T + S - (A + D) - bd m (B + E) =
    (T - A - bd m B) + (S - D - bd m E).
  have eBoundary : bd m (B + E) = bd m B + bd m E :=
    linearD (hom_as_linear (bd m)) B E.
  rewrite eBoundary !(opprD _ _).
  rewrite [T + S + (- A + - D)]addrACA.
  exact: (addrACA (T - A) (S - D) (- bd m B) (- bd m E)).
rewrite e.
have hUnion := @current_support_linear_union R h2 n m U hU 1
  (T - A - bd m B) (S - D - bd m E).
rewrite scale1r in hUnion.
by move=> x hx; case: (hUnion x hx); [exact: hSupp x|exact: hSupp' x].
Qed.

(** Source for [local_flat_current_near_negate]: simultaneous negation
    preserves the witness mass in Federer 4.3.16, pp. 455–456. *)
Lemma local_flat_current_near_negate W delta (T : C m) :
  local_flat_current_near W delta T -> local_flat_current_near W delta (-T).
Proof.
move=> [A [B [hA [hB [hMass hSupp]]]]].
exists (-A), (-B); split.
- exact: (subgroup_inv (@rectifiable_current_union_subgroup R h2 n m U hU)) hA.
split.
- exact: (subgroup_inv (@rectifiable_current_union_subgroup R h2 n m.+1 U hU)) hB.
split; first by rewrite !current_mass_negate.
have -> : -T - (-A) - bd m (-B) = -(T - A - bd m B).
  rewrite (linearN (hom_as_linear (bd m))) !opprK !opprB.
  by rewrite [bd m B + _]addrC [A + -T]addrC.
have hS := @current_support_linear_union R h2 n m U hU (-1)
  (T - A - bd m B) 0.
rewrite scaleN1r addr0 in hS.
move=> x hx; case: (hS x hx); first exact: hSupp x.
move=> hz _; exact: ((@current_empty_support_iff_zero R h2 n m U hU 0).2 erefl x hz).
Qed.

(** Source for [local_flat_current_near_room]: the strict mass
    threshold in 4.3.16, p. 455, leaves a positive margin. *)
Lemma local_flat_current_near_room W delta (T : C m) :
  local_flat_current_near W delta T ->
  exists eta : R, 0 < eta /\ local_flat_current_near W (delta - eta) T.
Proof.
move=> [A [B [hA [hB [hMass hSupp]]]]].
have [a [ha hMa]] := current_finite_mass_value (rectifiable_current_is_flat_finite_mass hA).2.
have [b [hb hMb]] := current_finite_mass_value (rectifiable_current_is_flat_finite_mass hB).2.
have h : a+b < delta by move: hMass; rewrite hMa hMb -EFinD lte_fin.
pose eta := (delta-(a+b))/2.
have heta : 0 < eta by rewrite /eta divr_gt0 ?subr_gt0 ?ltr0n.
exists eta; split=> //.
exists A, B; split=> //; split=> //; split=> //.
rewrite hMa hMb -EFinD lte_fin ltrBrDl.
have hpos : 0 < delta-(a+b) by rewrite subr_gt0.
have hhalf : eta < delta-(a+b) by
  rewrite /eta ltr_pdivrMr ?ltr0n // ltr_pMr ?ltr1n.
by move: hhalf; rewrite ltrBrDl addrC.
Qed.
End LocalFlatCurrentNeighbourhood.

(** Source for [local_flat_current_near_boundary]: continuity of the
    boundary in Federer 4.3.16, p. 456. Use the original residual as
    a filling for the boundary and apply boundary squared zero,
    4.1.7, pp. 355–356. *)
Lemma local_flat_current_near_boundary (R : realType) (h2 : (1+1:R)!=0)
    n m (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x) W delta
    (T : @current_space R h2 n U hU m.+1) :
  @local_flat_current_near R h2 n m.+1 U hU W delta T ->
  @local_flat_current_near R h2 n m U hU W delta (@current_boundary R h2 n m U hU T).
Proof.
move=> [A [B [hA [hB [hMass hSupp]]]]].
exists 0, A; split.
  exact: (subgroup_unit (@rectifiable_current_union_subgroup R h2 n m U hU)).
split=> //; split.
- rewrite current_mass_zero add0e.
  apply: le_lt_trans _ hMass.
  have h0 := @current_mass_nonnegative R h2 n m.+2 U hU B.
  by have h := leeD (lexx (@CurrentMass.value R h2 n m.+1 U hU A)) h0;
    rewrite adde0 in h.
rewrite subr0.
pose bd := @current_boundary R h2 n m U hU.
have <- : bd (T - A - @current_boundary R h2 n m.+1 U hU B) = bd T - bd A.
  rewrite !(linearB (hom_as_linear bd)).
  change (bd T - bd A - bd (@current_boundary R h2 n m.+1 U hU B) = bd T - bd A).
  by rewrite /bd (@current_boundary_squared R h2 n m U hU B) subr0.
move=> x hx hw.
exact: (@hSupp x (@current_boundary_support_subset R h2 n m U hU
  (T-A-@current_boundary R h2 n m.+1 U hU B) x hx) hw).
Qed.
