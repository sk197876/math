(** Allard (1972), Lemma 6.3, pp. 456–458.
    Restrict the weakly convergent sequence to a relatively
    compact ball about the origin. A tail has finite first
    variation there by the assumed limit. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals ereal topology normedtype sequences.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric Hom
  MetricSubsetBackground MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact IsotropyGroupTopology
  MeasureUP MeasureBasic RadonMeasureUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardLocalVarifolds AllardWeakTopology
  AllardCompactnessStatement AllardLocalFirstVariation AllardLocalWeightRegularity
  AllardLocalVarifoldOpenRestriction AllardExtendedLimits AllardOpenRestrictionWeak
  AllardCompactnessLocalInteger.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessIntegerNeighbourhood.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation L U := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc U := (set_val : L U -> GB).
Local Notation mu U V := (@local_varifold_weight R n k U V).
Local Notation eta U V := (@allard_local_total_first_variation R n k U V).
Variable T : projection_grassmann R n k.
Local Notation P := (set_val T : Hom E E).
Local Notation F := [set x : X | P x = x].
Variables (U W : set X) (d : R).
Variables (V_ : nat -> set (L U) -> \bar R) (V : set (L U) -> \bar R).

Theorem allard_6_3_neighbourhood :
  (0 < k <= n)%N -> 0 < d -> open U -> open W -> W `<=` U -> W (0 : X) ->
  (forall i, is_local_integral_varifold (V_ i)) -> allard_local_varifold V ->
  (forall A, V A = (d%:E * @set_varifold R n k F (inc U @` A))%E) ->
  (V_ : nat -> allard_weak_space R (L U)) @ \oo --> (V : allard_weak_space R (L U)) ->
  limn_esup (fun i => eta U (V_ i) W) = 0%E ->
  exists q : nat, d = (q%:R : R) /\ (0 < q)%N.
Proof.
move=> dim d0 open_U open_W W_U origin integral_V_ is_V plane weak variation_limit.
have [t t0 inside] := (metricType_numDomainType.nbhs_mdistP (0:X) W).1
  (open_nbhs_nbhs (conj open_W origin)).
pose r := t/2.
have r0 : 0 < r by rewrite /r divr_gt0 ?ltr0n.
have rt : r < t by rewrite /r ltr_pdivrMr ?ltr0n // -{1}(mulr1 t) ltr_pM2l ?ltr1n.
pose B := metric_open_ball (0:X) r.
pose C := metric_closed_ball (0:X) r.
have B_C : B `<=` C by move=> x hx; exact: ltW hx.
have C_W : C `<=` W by move=> x hx; exact: (inside x (le_lt_trans hx rt)).
have C_U : C `<=` U := subset_trans C_W W_U.
have B_U : B `<=` U := subset_trans B_C C_U.
have B_W : B `<=` W := subset_trans B_C C_W.
have open_B : open B := metric_open_ball_open (0:X) r.
have origin_B : B 0 by change (mdist (0:X) 0 < r); rewrite mdistxx.
have compact_pre : compact ((inc U) @^-1` (pi @^-1` C)).
  apply: (@set_type_compact_preimage GB (pi @^-1` U)).
  - exact: (@grassmann_bundle_point_proper R n k C (@euclidean_closed_metric_ball_compact R n 0 r)).
  - by move=> z hz; apply: C_U.
have [j0 _ eventually] := limn_esup_lt (u := fun i => eta U (V_ i) W) (c := (1:R)%:E)
  ltac:(by rewrite variation_limit lte_fin ltr01).
pose tail i := V_ (i+j0)%N.
have is_tail i := (integral_V_ (i+j0)%N).1.
have upward i : (j0 <= i+j0)%N by rewrite leq_addl.
have weak_tail : (tail : nat -> allard_weak_space R (L U)) @ \oo --> (V : allard_weak_space R (L U)).
  by rewrite /tail cvg_shiftn.
pose restrict := @allard_local_open_restrict R n k U B.
pose Z_ i := restrict (tail i).
pose Z := restrict V.
have integral_Z_ i :=
  @allard_local_open_restrict_integral R n k U B B_U open_B _ (integral_V_ (i+j0)%N).
have is_Z := @allard_local_open_restrict_varifold R n k U B B_U open_B _ is_V.
have weak_Z := @allard_open_restriction_weak R n k U B tail V
  open_U open_B B_U is_tail is_V weak_tail.
have plane_Z A : Z A = (d%:E * @set_varifold R n k F (inc B @` A))%E.
  rewrite /Z /restrict allard_local_open_restrictE // plane.
  congr (_ * @set_varifold _ _ _ _ _)%E.
  apply/seteqP; split=> z.
  - by move=> [w [v hv <-] <-]; exists v.
  - move=> [w hw <-]; have inside_w : (pi @^-1` U) (inc B w) := B_U _ (set_valP w).
    exists (SigSub (mem_set inside_w) : L U); last by [].
    exists w; first exact: hw.
    by apply: val_inj.
have finite_mass i : (mu B (Z_ i) B < +oo)%E.
  rewrite /Z_ /restrict allard_local_open_restrict_weight setIid.
  rewrite allard_local_weightE.
  apply: le_lt_trans _ (radon_compact_finite (is_tail i).2 compact_pre).
  exact: (measure_mono (is_tail i).1 (fun z hz => B_C _ hz)).
have variation_on i A : A `<=` B -> eta B (Z_ i) A = eta U (tail i) A.
  exact: (@allard_local_open_restrict_variation R n k U B B_U open_B _ A (is_tail i)).
have variation_bound i A : A `<=` B -> (eta B (Z_ i) A <= eta U (tail i) W)%E.
  move=> A_B; rewrite (variation_on i A A_B).
  exact: (measure_mono (allard_local_total_first_variation_is_measure (is_tail i))
    (subset_trans A_B B_W)).
have finite_variation i A : compact A -> A `<=` B -> (eta B (Z_ i) A < +oo)%E.
  move=> _ A_B.
  have first_bound := variation_bound i A A_B.
  have strict_bound := eventually (i+j0)%N (upward i).
  apply: le_lt_trans first_bound _.
  exact: lt_trans strict_bound (ltry _).
have small_variation : limn_esup (fun i => eta B (Z_ i) B) = 0%E.
  apply/le_anti/andP; split.
  - apply: limn_esup_le=> c c0.
    have [i0 _ eventually_c] := limn_esup_lt (u := fun i => eta U (V_ i) W)
      ltac:(by rewrite variation_limit; exact: c0).
    exists i0=> // i ge_i.
    apply: le_trans (variation_bound i B (@subset_refl X B)) _.
    have i_le : (i <= i+j0)%N by rewrite leq_addr.
    exact: ltW (eventually_c _ (leq_trans ge_i i_le)).
  - rewrite limn_esupE; apply: le_ereal_inf_tmp=> _ [N _ <-].
    apply: le_trans (measure_nonnegative (allard_local_total_first_variation_is_measure
      (integral_Z_ N).1) B) _.
    apply: ereal_sup_ubound; by exists N=> //; exact: leqnn.
exact: (@allard_6_3_local R n k T B d Z_ Z dim d0 open_B origin_B
  integral_Z_ finite_mass finite_variation is_Z plane_Z weak_Z small_variation).
Qed.

End CompactnessIntegerNeighbourhood.
