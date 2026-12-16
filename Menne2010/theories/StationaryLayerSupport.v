(** Menne (2010), proof of 3.7, p. 383, using 3.1.
    The normal heights in a closed ball strictly inside
    the unit ball form a finite family. Each retained
    height has the positive integer weight of its slice. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom FiniteCoordinates EuclideanClosedBallCompact CompactFiniteCover
  NormMetricScaleContinuity MetricClosedBalls CoveringFamilyUP HausdorffMeasure
  MeasureSupport MeasureAlmostUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardOrthogonalComplement
  AllardFirstVariationFunctional AllardRectifiableSeries AllardProjectionGapDecomposition
  AllardOrthogonalProjectors.
From Menne2010 Require Import FlatLayerStationaryBall.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryLayerSupport.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation U := (@metric_open_ball R X (0 : X) 1).
Local Notation C r := (@metric_closed_ball R X (0 : X) r).
Local Notation N := (inner_norm IP).
Local Notation H := (@hausdorff_measure R X k).
Variable (V : set GB -> \bar R) (T : projection_grassmann R n k).
Local Notation P := (set_val T : Hom E E).
Local Notation Q := (orthogonal_projector_perp P).
Local Notation normal := (Q : X -> X).
Local Notation mu := (varifold_weight V).
Local Notation S := (measure_support mu).
Local Notation heights := (normal @` (U `&` S)).
Local Notation layer y := [set x : X | P (x-y) = x-y].

Theorem menne_3_7_stationary_layer_support r :
  is_integral_varifold V -> r < 1 -> is_stationary_in V U ->
  measure_almost_everywhere_on V
    (@grassmann_bundle_point R n k @^-1` U) [set z : GB | z.2 = T] ->
  exists F : {fset X},
    [ /\ [set` F] = C r `&` heights,
      (forall y, y \in F -> P y = 0),
      (forall x, C r x -> S x -> exists y, y \in F /\ layer y x) &
      forall y, y \in F -> exists m : nat, (0 < m)%N /\
        forall A : set X, A `<=` U `&` layer y -> mu A = (m%:R%:E * H A)%E ].
Proof.
move=> integral_V r1 stationary fixed.
have [relative discrete layer_values] := @menne_3_1_stationary_ball R k l V T 0 1
  integral_V ltr01 stationary fixed.
have normalE x : Q x = x-P x by exact: orthogonal_projector_perpE.
have normal_kernel x : P (Q x) = 0.
  exact: (orthogonal_projector_perp_annihilates (projection_grassmannP T) x).
have normal_norm x : N (Q x) <= N x.
  have spec := projection_grassmannP T.
  exact: (@allard_projector_nonexpansion R n P
    (orthogonal_projector_idempotent spec) (orthogonal_projector_symmetric spec) x).2.
have radius x : mdist (0:X) x = N x.
  by rewrite inner_metric_distanceE sub0r inner_normN.
have normal_map : (fun x : X => (x-P x : X)) = normal.
  by apply: funext=> x; symmetry; exact: normalE.
rewrite normal_map in relative discrete.
have [A [closed_A support_A]] := relative.
have normal_image : normal @` U = U `&` [set y : X | P y = 0].
  apply/seteqP; split=> y.
  - move=> [x Ux <-]; split; last exact: normal_kernel.
    change (mdist (0:X) (Q x : X) < 1).
    have Ux' : N x < 1 by rewrite -radius.
    by rewrite radius; exact: le_lt_trans (normal_norm x) Ux'.
  - move=> [Uy Py]; exists y=> //; by rewrite normalE Py subr0.
pose K := C r `&` heights.
have closed_kernel : closed [set y : X | P y = 0].
  have continuous_P : continuous (P : X -> X).
    apply: (@metric_fixed_lipschitz_continuous R X X _ 1 ler01)=> x y.
    rewrite !inner_metric_distanceE -linearB mul1r.
    have spec := projection_grassmannP T.
    exact: (@allard_projector_nonexpansion R n P
      (orthogonal_projector_idempotent spec) (orthogonal_projector_symmetric spec) (x-y)).1.
  have continuous_zero : continuous (fun _ : X => (0:X)).
    exact: cst_continuous.
  exact: (@closed_equalizer X X (fun x : X => (P x : X)) (fun _ => (0:X))
    (@metric_hausdorff R X) continuous_P continuous_zero).
have compact_K : compact K.
  have inside : C r `<=` U by move=> x hx; exact: le_lt_trans hx r1.
  have same : K = C r `&` ([set y : X | P y = 0] `&` A).
    rewrite /K support_A -/(normal @` U) normal_image; apply/seteqP; split=> x.
    - by move=> [Cx [[_ Px] Ax]].
    - by move=> [Cx [Px Ax]]; split=> //; split=> //; split=> //; exact: inside.
  rewrite same.
  exact: (compact_closedI (@euclidean_closed_metric_ball_compact R n 0 r)
    (closedI closed_kernel closed_A)).
have choose_open x : exists O : set X, K x -> [ /\ open O, O x & O `&` heights = [set x] ].
  case: (pselect (K x))=> [Kx|not_Kx].
  - have [O good] := discrete x Kx.2; by exists O.
  - by exists setT=> Kx; exfalso; exact: not_Kx Kx.
have [O open_O] := choice choose_open.
have cover : K `<=` \bigcup_(x in K) O x.
  move=> x Kx.
  have [_ at_x _] := open_O x Kx.
  by exists x.
have opens x : K x -> open (O x).
  by move=> Kx; have [hx _ _] := open_O x Kx.
have [F F_K F_cover] := @compact_open_finite_cover X X K O K compact_K opens cover.
have F_in x : x \in F -> K x by move=> Fx; exact: set_mem (F_K x Fx).
have equality : [set` F] = K.
  apply/seteqP; split; first exact: F_in.
  move=> x Kx; have [y Fy Oy] := F_cover x Kx.
  have : (O y `&` heights) x := conj Oy Kx.2.
  have [_ _ singleton] := open_O y (F_in y Fy).
  by rewrite singleton=> ->.
exists F; split=> //.
- move=> y Fy; have [x _ <-] := (F_in y Fy).2.
  exact: normal_kernel.
- move=> x Cx Sx; have Ux : U x := le_lt_trans Cx r1.
  exists (Q x); split.
    change ([set` F] (Q x)).
    rewrite equality; split; last by exists x.
    change (is_true (mdist (0:X) x <= r)) in Cx.
    change (is_true (mdist (0:X) (Q x : X) <= r)).
    by rewrite !radius in Cx *; exact: le_trans (normal_norm x) Cx.
  change (P (x-Q x) = x-Q x).
  by rewrite normalE subKr (orthogonal_projector_idempotent (projection_grassmannP T)).
- move=> y Fy; have [x [Ux Sx] <-] := (F_in y Fy).2.
  have [m [positive _ value_m]] := layer_values x Ux.
  exists m; split; first exact: positive.1 Sx.
  move=> A' in_slice; apply: value_m=> z Az.
  have [Uz model] := in_slice z Az; split=> //.
  change (P (z-Q x) = z-Q x) in model.
  rewrite -(hom_as_linearE P) linearB !hom_as_linearE normal_kernel subr0 in model.
  change (P (z-x) = z-x).
  have decomposition : Q x+P x = x by rewrite normalE subrK.
  rewrite -(hom_as_linearE P) linearB !hom_as_linearE model.
  by rewrite -addrA -opprD [Q x + P x]decomposition.
Qed.

End StationaryLayerSupport.
