(** Federer (1969), 4.5.9(31), p. 504. For a positive
    regular level of a smooth compactly supported function,
    the superlevel volume is bounded by the Hausdorff measure
    of the level through the sharp constant of 3.2.44, p. 278. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  RealMetricBackground NormRegularity NormClassOneUP CovariantMeasureOpenMeasurability
  EuclideanOneCoordinate RegularFibreSubmanifold CompactSubmanifoldRectifiable
  RectifiableElementary RectifiableBoundaryIsoperimetric HausdorffMeasure
  EuclideanLebesgueDimensions EuclideanLebesgueBoxes EuclideanBallVolume RealPower
  MeasureUP MeasureBasic RectifiableFiniteHausdorffMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphRegularLevelIsoperimetric.
Variable R : realType.
Variable k : nat.
Local Notation n := (k.+2).
Local Notation X j := (R_n R j).
Local Notation N j := (inner_norm (@euclidean_inner_productP R j)).
Local Notation hN j := (inner_norm_real_norm (@euclidean_inner_productP R j)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (@setT (X n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation H := (@hausdorff_measure R Y k.+1).
Local Notation e := (@euclidean_one_embed R).
Local Notation p := (@euclidean_one_project R).
Variables (f : X n -> X 1) (D : X n -> Hom (X n) (X 1)).
Hypothesis hf : norm_class (hN n) (hN 1) Full f 1%N.
Hypothesis hD : @is_norm_class_one_field R (X n) (X 1) (N n) (N 1) Full f D.
Hypothesis hCont : continuous (fun x : Y => (p (f x) : real_line_metric R)).
Variable K : set Y.
Hypothesis hK : compact K.
Hypothesis hOff : forall x, ~ K x -> f x = 0.
Variable s : R.
Hypothesis hs : 0 < s.
Hypothesis hReg : forall x, f x = e s -> forall z, exists v, D x v = z.
Local Notation E := [set x : Y | s < p (f x)].
Local Notation L := [set x : Y | f x = e s].
Local Notation hIsop := (n%:R * real_power (euclidean_unit_ball_volume R n) (n%:R)^-1).

(** Source for [subgraph_regular_level_isoperimetric]: the
    regular-level estimate of Federer 4.5.9(31), p. 504.
    Only the containment of the topological boundary in the
    level set is needed in applying 3.2.44, p. 278. *)
Lemma subgraph_regular_level_isoperimetric :
  (H L < +oo)%E /\ ((hIsop * real_power (fine (Leb E)) (k.+1%:R/n%:R))%:E <= H L)%E.
Proof.
have hE : @open Y E := @real_strict_upper_level_open R Y (fun x => p (f x)) s hCont.
have hL' : L = (fun x : Y => p (f x)) @^-1` [set s].
  apply/seteqP; split=> x.
  - by move=> hx; change (p (f x)=s); rewrite hx euclidean_one_embedK.
  - move=> hx; change (p (f x)=s) in hx.
    by apply: (can_inj (@euclidean_one_projectK R)); rewrite hx euclidean_one_embedK.
have hLC : @closed Y L.
  rewrite hL'; apply: ((@continuous_closedP Y (real_line_metric R) _).1 hCont).
  exact: accessible_closed_set1 (hausdorff_accessible (@metric_hausdorff R (real_line_metric R))) s.
have hLK : L `<=` K.
  move=> x hx; apply: contrapT=> hX.
  have hr : (0:R) = s.
    have e0 : p (0 : X 1)=0 by rewrite /euclidean_one_project ffunE.
    by rewrite -e0 -(@hOff x hX) hx euclidean_one_embedK.
  by move: hs; rewrite -hr ltxx.
have hEC : E `<=` K.
  move=> x hx; apply: contrapT=> hX.
  change (is_true (s < p (f x))) in hx.
  by move: hx; rewrite (@hOff x hX) /euclidean_one_project ffunE ltNge (ltW hs).
have hKC : closed K := compact_closed (@metric_hausdorff R Y) hK.
have hLE : compact L := @subclosed_compact Y L K hLC hK hLK.
have hEK : closure E `<=` K.
  have h := @closureS Y E K hEC.
  by rewrite -((@closure_id Y K).1 hKC) in h.
have hFin : (Leb (closure E) < +oo)%E.
  exact: (le_lt_trans (@measure_mono R Y Leb hLeb _ _ hEK) (@euclidean_compact_finite R n K hK)).
have hLCut : closure E `\` interior E `<=` L.
  pose V : set Y := [set x | s <= p (f x)].
  have hV : closed V := @real_closed_upper_level_closed R Y (fun x => p (f x)) s hCont.
  have hSub : E `<=` V by move=> x hx; exact: ltW hx.
  have hCV := @closureS Y E V hSub.
  rewrite -((@closure_id Y V).1 hV) in hCV.
  rewrite ((@interior_id Y E).1 hE) hL'.
  move=> x [hx hNot].
  change (p (f x)=s); apply/eqP; rewrite eq_le (hCV x hx) andbT.
  by rewrite leNgt; exact/negP.
have hM := @regular_fibre_submanifold R n 1 1 f D (e s) (leqnn 1) hf hD hReg.
rewrite subn1 in hM.
have hRect := @compact_submanifold_rectifiable R n k.+1 1 L L (leqnn 1) hM (@subset_refl _ _) hLE.
split; first exact: rectifiable_finite_hausdorff_mass hRect.
have hIso := @federer_3_2_44 R k E hFin (rectifiable_subset hLCut hRect).
have hUpper := @measure_mono R Y H (@hausdorff_measure_is_measure R Y k.+1) _ _ hLCut.
have hMo := @measure_mono R Y Leb hLeb E (closure E) (@subset_closure Y E).
have hFinE := le_lt_trans hMo hFin.
have hNumE : Leb E \is a fin_num by rewrite (ge0_fin_numE (measure_nonnegative hLeb E)).
have hNumC : Leb (closure E) \is a fin_num by rewrite (ge0_fin_numE (measure_nonnegative hLeb (closure E))).
have hPow : real_power (fine (Leb E)) (k.+1%:R/n%:R) <=
    real_power (fine (Leb (closure E))) (k.+1%:R/n%:R).
  apply: real_power_monotone.
  - rewrite -lee_fin (fineK hNumE); exact: measure_nonnegative hLeb E.
  - by rewrite -lee_fin (fineK hNumE) (fineK hNumC).
  - by rewrite divr_gt0 ?ltr0Sn.
have hN0 : (0:R) <= n%:R by rewrite ler0n.
have hIs0 : 0 <= hIsop := mulr_ge0 hN0 (real_power_nonnegative _ _).
apply: le_trans _ (le_trans hIso hUpper).
rewrite lee_fin.
exact: (ler_wpM2l hIs0 hPow).
Qed.
End SubgraphRegularLevelIsoperimetric.
