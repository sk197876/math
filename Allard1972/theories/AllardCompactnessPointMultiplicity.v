(** Allard (1972), end of the proof of 6.4, pp. 458–459.
    Select close centres in the same integral approximants that
    produce the weak planar blowup. The variation on the open
    unit ball tends to zero, so 6.3 gives integer multiplicity. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions cardinality reals ereal topology normedtype sequences lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric Hom
  MetricSubsetBackground MetricClosedBalls CoveringFamilyUP MeasureUP MeasureBasic
  RealExponentialSealed.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardRectifiableSeries
  AllardWeakTopology AllardLocalVarifolds AllardLocalFirstVariation AllardFirstVariationFunctional
  AllardLocalWeightRegularity AllardCompactnessStatement AllardExtendedLimits
  AllardVarifoldBlowup AllardVarifoldTangents AllardLocalVarifoldSimilarity
  AllardCompactnessInteger AllardCompactnessCutSequence AllardIntegralVarifoldBlowup
  AllardCompactnessDiagonal AllardBlowupMovingCentre AllardCompactnessBlowupVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessPointMultiplicity.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation GA := (projection_grassmann R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation B := (@metric_closed_ball R X).
Local Notation unit_ball := (metric_open_ball (0:X) 1).
Local Notation WS := (allard_weak_space R GB).
Variables (U W K : set X) (a : X) (D M : R) (p : nat).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variables (V_ : nat -> set L -> \bar R) (V : set L -> \bar R).
Local Notation cut v := (@allard_local_base_cut R n k U v K).
Local Notation mu v := (@local_varifold_weight R n k U v).
Local Notation eta v := (@allard_local_total_first_variation R n k U v).
Local Notation ratio j y := (forall r, 0 < r -> r < D ->
  (eta (V_ j) (B y r) <= p%:R%:E * mu (V_ j) (B y r))%E).
Variable (T : GA) (d : R) (C : set GB -> \bar R).
Local Notation F := [set x : X | (set_val T : Hom E E) x = x].
Local Notation exp := (@RealExponential.exponential R).

Theorem allard_6_4_point_multiplicity : (0 < k <= n)%N -> open U ->
  compact K -> K `<=` U -> W `<=` interior K -> 0 < D -> 0 <= M ->
  (forall j, is_local_integral_varifold (V_ j)) -> allard_local_varifold V ->
  (V_ : nat -> allard_weak_space R L) @ \oo --> (V : allard_weak_space R L) ->
  mu V (K `\` interior K) = 0%E ->
  (forall j, (mu (V_ j) K <= M%:E)%E) ->
  (forall j A, compact A -> A `<=` U -> (eta (V_ j) A < +oo)%E) ->
  (forall N e, 0 < e -> exists j y, (N <= j)%N /\ mdist a y < e /\ B y D `<=` W /\ ratio j y) ->
  0 < d -> (forall A, C A = (d%:E * @set_varifold R n k F A)%E) ->
  varifold_tangents (cut V) a C ->
  exists q : nat, d = (q%:R : R) /\ (0 < q)%N.
Proof.
move=> dim open_U compact_K K_U W_int D0 M0 integral_V_ is_V weak null_boundary
  mass_bound finite_variation centres d0 plane tangent.
have [integral_cut is_cut weak_cut] := @allard_6_4_compact_cut_sequence R n k U K V_ V
  open_U compact_K K_U integral_V_ is_V weak null_boundary.
have [is_C [c [c0 c_inf weak_blowup]]] := (@varifold_tangents_blowup R n k (cut V) a C is_cut).1 tangent.
have /cvgryPgt large_enough := c_inf.
have [l0 _ above] := large_enough (2/D).
pose h l := c (l+l0)%N.
have h0 l : 0 < h l := c0 _.
have large l : 2/h l < D.
  have compare : 2/D < h l := above _ (leq_addl l l0).
  move: compare; rewrite (ltr_pdivrMr (h l) 2 D0) [h l*D]mulrC.
  by rewrite (ltr_pdivrMr D 2 (h0 l)).
have h_inf : h @ \oo --> +oo by rewrite /h cvg_shiftn.
have weak_approx : (fun l => (varifold_blowup (cut V) a (h l) : WS)) @ \oo --> (C : WS).
  pose sequence j := (varifold_blowup (cut V) a (c j) : WS).
  change ((fun l => sequence (l+l0)%N) @ \oo --> (C : WS)).
  by rewrite cvg_shiftn.
pose Z l j (y : X) := (varifold_blowup (cut (V_ j)) y (h l) : WS).
pose good l j (y : X) := (l <= j)%N /\ mdist a y < (l.+1%:R)^-1 /\ B y D `<=` W /\ ratio j y.
have integral_Z l j y := allard_integral_varifold_blowup y (h0 l) (integral_cut j).
have cut_mass j : (cut (V_ j) setT <= M%:E)%E.
  change ((varifold_weight (cut (V_ j))) setT <= M%:E)%E.
  by rewrite allard_local_base_cut_weight setTI; exact: mass_bound.
have choose_good l O : nbhs (varifold_blowup (cut V) a (h l) : WS) O ->
    exists j y, good l j y /\ O (Z l j y).
  move=> near_O.
  have [N [e [e0 all_close]]] := @allard_6_4_blowup_moving_centre R n k
    (fun j => cut (V_ j)) (cut V) a (h l) M (h0 l) M0 (fun j => (integral_cut j).1)
    is_cut cut_mass weak_cut O near_O.
  have eps0 : 0 < (l.+1%:R : R)^-1 by rewrite invr_gt0 ltr0Sn.
  have both0 : 0 < Num.min e (l.+1%:R)^-1 by rewrite lt_min e0 eps0.
  have [j [y [index [close [ball_W ratio_y]]]]] := centres (maxn N l) _ both0.
  move: index; rewrite geq_max=> /andP [Nj lj].
  move: close; rewrite lt_min=> /andP [de dl].
  exists j, y; split; first by split=> //; split=> //.
  exact: all_close j y Nj de.
have [Q [countable_Q dense_Q]] := @grassmann_bundle_separable R n k.
have [j [y [good_j weak_Z]]] := @allard_6_4_diagonal R GB Q X C
  (fun l => varifold_blowup (cut V) a (h l)) Z good countable_Q dense_Q
  (@grassmann_bundle_locally_compact R n k) (varifold_allard_radon is_C) weak_approx
  (fun l i x _ => varifold_allard_radon (integral_Z l i x).1) choose_good.
pose M_D := M/(D^+k).
pose bound := 2^+k * p%:R * M_D * exp (p%:R*D).
have rate l : (total_first_variation (Z l (j l) (y l)) unit_ball <= (bound/h l)%:E)%E.
  have [_ [_ [inside ratio_y]]] := good_j l.
  have inside_K := subset_trans inside (subset_trans W_int (@interior_subset X K)).
  have inside_U := subset_trans inside_K K_U.
  have mass_D : (mu (V_ (j l)) (B (y l) D) <= (D^+k*M_D)%:E)%E.
    rewrite /M_D mulrC divfK ?gt_eqF ?exprn_gt0 //.
    exact: le_trans (@measure_mono R X (mu (V_ (j l)))
      (allard_local_weight_is_measure (integral_V_ (j l)).1) _ _ inside_K) (mass_bound (j l)).
  have pre_inside : allard_similarity (h l) (y l) @^-1` unit_ball `<=` interior K.
    apply: subset_trans (@allard_6_4_unit_ball_preimage R n (y l) (h l) (h0 l)) _.
    move=> x close; apply: W_int; apply: inside.
    exact: le_trans close (ltW (large l)).
  have scaled := @allard_blowup_open_variation R n k (cut (V_ (j l))) (y l) (h l) unit_ball
    (integral_cut (j l)).1 (h0 l) (metric_open_ball_open (0:X) 1).
  have same := @allard_local_total_first_variationE R n k U (V_ (j l)) (integral_V_ (j l)).1 K _
    compact_K K_U pre_inside.
  rewrite -same in scaled.
  exact: (@allard_6_4_blowup_variation_rate R n k U (V_ (j l)) (y l) p%:R (h l) D M_D _
    open_U (integral_V_ (j l)).1 (finite_variation (j l)) inside_U (ler0n R p) (h0 l)
    (large l) mass_D ratio_y scaled).
have small_variation : limn_esup (fun l => total_first_variation (Z l (j l) (y l)) unit_ball) = 0%E.
  apply/le_anti/andP; split.
  - apply: limn_esup_le=> b positive.
    have b0 : 0 < b by move: positive; rewrite lte_fin.
    have /(@cvgryPgt R) far := h_inf.
    apply: (filterS _ (far (bound/b)))=> l large_l.
    apply: le_trans (rate l) _; rewrite lee_fin; apply: ltW.
    have at_l : bound/b < h l := large_l.
    move: at_l; rewrite (ltr_pdivrMr (h l) bound b0).
    by rewrite (ltr_pdivrMr b bound (h0 l)) [b*h l]mulrC.
  - rewrite limn_esupE; apply: le_ereal_inf_tmp=> _ [N _ <-].
    have nonnegative := total_first_variation_ge0 unit_ball (integral_Z N (j N) (y N)).1.
    apply: le_trans nonnegative _.
    by apply: ereal_sup_ubound; exists N=> //; exact: leqnn.
have origin : unit_ball 0 by change (mdist (0:X) 0 < 1); rewrite mdistxx ltr01.
exact: (@allard_6_3 R n k T (fun l => Z l (j l) (y l)) C d unit_ball
  dim d0 (metric_open_ball_open (0:X) 1) origin (fun l => integral_Z l (j l) (y l)) is_C
  plane weak_Z small_variation).
Qed.

End CompactnessPointMultiplicity.
