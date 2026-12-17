(** Federer (1969), 4.3.13, p. 452: the coordinate slices
    agree on overlapping oriented charts, as actual currents
    on a common Hausdorff conull set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormBoundedLinearTopology
  NormOpenPreimage OpenLocalLipschitzCompact InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentCoefficientNorms CurrentSpaces FlatCurrentsUP
  LipschitzUP LipschitzBasic MetricLocalLipschitzComposition MetricLipschitzComposition
  MapSliceDefinition SliceManifoldCoordinateChange SliceManifoldCharts SliceManifoldChartTransition
  SliceManifoldChartSlice HausdorffMeasure MeasureAlmostUP MeasureAlmostBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceManifoldChartAgreement.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N D j k : nat.
Local Notation n := j.+1.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation Z := (R_n R D).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R D)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R D)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation ZT := (real_norm_metric_space hNZ).
Local Notation YI := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation ZI := (inner_metric_space (@euclidean_inner_productP R D)).
Local Notation FullY := (fun _ : Y => True).
Local Notation FullZ := (fun _ : Z => True).
Local Notation H := (@hausdorff_measure R ZI n).
Local Notation hH := (@hausdorff_measure_is_measure R ZI n).
Local Notation A c := (slice_manifold_chart_neighbourhood c).
Local Notation V c := (slice_manifold_chart_parameter c).
Local Notation phi c := (slice_manifold_chart_forward c).
Local Notation chi c := (slice_manifold_chart_backward c).
Local Notation s c := (slice_manifold_chart_sign c).
Variable B : set Z.
Local Notation BT := [the topologicalType of set_type (B : set ZT)].
Variable P : BT -> real_norm_metric_space (@current_vector_mass_real_norm R h2 D n).
Variables c1 c2 : @slice_manifold_chart R h2 D n B P.
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable f : X -> Z.
Hypothesis hf : @is_locally_metric_lipschitz R XT ZT U f.
Hypothesis hfB : forall x, U x -> B (f x).
Arguments hfB : clear implicits.
Local Notation ff c := (fun x => phi c (f x)).
Local Notation hPhi c := (@metric_lipschitz_is_local R ZT YT FullZ (phi c)
  (slice_manifold_chart_forward_lipschitz c)).
Local Notation hff c := (@metric_local_lipschitz_composition R XT ZT YT U FullZ
  f (phi c) (fun _ _ => Logic.I) hf (hPhi c)).
Variable T : @current_space R h2 N U hU (k+n).
Hypothesis hT : @is_flat_current R h2 N (k+n) U hU T.
Hypothesis hSupp : forall x, @current_support R h2 N U hU (k+n) T x -> (A c1 `&` A c2) (f x).
Local Notation S c z := (@slice_manifold_chart_slice R h2 N D j k B P c U hU f hf T hT z).
Local Notation E c y := (@map_slice R h2 N n k U hU (ff c) (hff c) T hT y).

(** Source for [slice_manifold_chart_agreement]: the consistency
    statement of Federer 4.3.13, p. 452. Use the actual degree law
    4.3.2(6), pp. 438–439, the chart transition sign and the null-set
    transfer from 2.10.11, p. 176. *)
Theorem slice_manifold_chart_agreement :
  measure_almost_everywhere H [set z | (B `&` (A c1 `&` A c2)) z -> S c1 z = S c2 z].
Proof.
pose O : set Y := [set y | V c1 y /\ A c2 (chi c1 y)].
pose g : Y -> Y := fun y => phi c2 (chi c1 y).
pose inv : Y -> Y := fun y => phi c1 (chi c2 y).
have hGLip := @metric_lipschitz_whole_composite R YI ZI YI (chi c1) (phi c2)
  (slice_manifold_chart_backward_lipschitz c1) (slice_manifold_chart_forward_lipschitz c2).
have hInv := @metric_lipschitz_whole_composite R YI ZI YI (chi c2) (phi c1)
  (slice_manifold_chart_backward_lipschitz c2) (slice_manifold_chart_forward_lipschitz c1).
pose hg := @metric_lipschitz_is_local R YT YT FullY g hGLip.
pose hgf := @metric_local_lipschitz_composition R XT YT YT U FullY (ff c1) g
  (fun _ _ => Logic.I) (hff c1) hg.
have [Dg hDg] := @slice_manifold_chart_transition_differential R h2 D n B P c1 c2.
have hSuppO x : @current_support R h2 N U hU (k+n) T x -> O (ff c1 x).
  move=> hx; have hxA := @hSupp x hx.
  split; first exact: (slice_manifold_chart_forward_range c1 hxA.1).
  change (A c2 (chi c1 (phi c1 (f x)))).
  by rewrite (slice_manifold_chart_backward_cancel c1 (conj (hfB x hx.1) hxA.1)); exact: hxA.2.
have hTransition := @slice_manifold_coordinate_change R h2 N j k U hU (ff c1) (hff c1)
  g hg inv hInv O (fun y hy => @slice_manifold_chart_transition_cancel R h2 D n B P c1 c2 y hy)
  (fun _ => s c1 * s c2) Dg (fun y hy => (@hDg y hy).1) (fun y hy => (@hDg y hy).2) T hT hSuppO.
pose W : set X := [set x | U x /\ A c1 (f x)].
have hOpen : @open XT W := @norm_class_zero_open_preimage R X Z NX NZ hNX hNZ U (A c1) f
  (@norm_open_local_lipschitz_class_zero R X Z NX NZ hNX hNZ U f hU hf)
  (@slice_manifold_chart_neighbourhood_open R h2 D n B P c1).
have hW x : W x -> norm_domain_interior NX W x.
  move=> hx; apply: (@norm_domain_interior_neighbourhood R X NX hNX W x).2.
  exact: (open_nbhs_nbhs (conj hOpen hx)).
have hWU : W `<=` U by move=> x [].
have hTW : @current_support R h2 N U hU (k+n) T `<=` W.
  by move=> x hx; split; [exact: hx.1| exact: (@hSupp x hx).1].
have hLocalAgree x : W x -> g (ff c1 x) = ff c2 x.
  by move=> [hx hxA]; rewrite /g (slice_manifold_chart_backward_cancel c1 (conj (hfB x hx) hxA)).
have hAgree y := @slice_manifold_chart_map_locality R h2 N j k U hU W hW hWU
  (fun x => g (ff c1 x)) (ff c2) hgf (hff c2) hLocalAgree T hT hTW y.
have hAE := @slice_manifold_chart_transfer_almost R h2 D j B P c1 _ hTransition.
apply: (measure_almost_everywhere_mono hH _ hAE)=> z hz [hzB [hz1 hz2]].
have hIz : chi c1 (phi c1 z) = z := slice_manifold_chart_backward_cancel c1 (conj hzB hz1).
have hO : O (phi c1 z).
  split.
  - change (V c1 (phi c1 z)).
    exact: (@slice_manifold_chart_forward_range R h2 D n B P c1 z hz1).
  - change (A c2 (chi c1 (phi c1 z))); by rewrite hIz; exact: hz2.
have h := hz (conj hzB hz1) hO.
rewrite hAgree /g hIz in h.
have hs2 : s c2 * s c2 = 1.
  by case: (slice_manifold_chart_sign_unit c2)=> ->; rewrite ?mul1r // mulN1r opprK.
change (S c1 z = S c2 z); rewrite /slice_manifold_chart_slice.
case: (pselect ((B `&` A c1) z))=> h1; last by exfalso; exact: h1 (conj hzB hz1).
case: (pselect ((B `&` A c2) z))=> h2z; last by exfalso; exact: h2z (conj hzB hz2).
by rewrite h (scalerA (s c2) (s c1 * s c2)) (mulrCA (s c2) (s c1) (s c2)) hs2 mulr1.
Qed.
End SliceManifoldChartAgreement.
