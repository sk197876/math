(** Federer (1969), 4.2.15, p. 413. A chart image of an
    actual integral flat current is rectifiable by factoring
    through the Euclidean space of the current's degree. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness SmoothCompactSet CurrentSpaces CurrentBoundary
  CurrentAboveDimension FlatCurrentsUP IntegralCurrentClassesUP
  IntegralCurrentInclusions LipschitzUP LipschitzBasic
  CurrentLipschitzCompactImage CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic CurrentFlatLipschitzComposition
  CurrentFlatLipschitzProofIndependence
  RectifiableCurrentPushforward
  BoundaryRectifiabilityChartImage NuBoundaryChartPush.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryChartImage.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X d := (R_n R d).
Local Notation NX d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNX d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation XT d := (real_norm_metric_space (hNX d)).
Local Notation Full d := (@setT (X d)).
Local Notation hFull d := (fun (x : X d) (_ : True) =>
  norm_full_domain_interior (NX d) x).
Local Notation C d k := (@current_space R h2 d (Full d) (hFull d) k).
Local Notation GIF d k :=
  (@is_integral_flat_current R h2 d (Full d) (hFull d) k).
Local Notation Flat d k := (@is_flat_current R h2 d k (Full d) (hFull d)).
Local Notation Rect d k :=
  (@is_rectifiable_current R h2 d (Full d) (hFull d) k).

(** Source for [nu_boundary_chart_top_integral_flat_rectifiable]:
    the definition of the integral flat group, Federer 4.1.24,
    p. 381, has a rectifiable filling term whose degree exceeds
    the ambient dimension in the intermediate space on p. 413.
    That filling is zero by 4.1.10, p. 364. *)
Lemma nu_boundary_chart_top_integral_flat_rectifiable (T : C m m) :
  GIF m m T -> Rect m m T.
Proof.
move=> [K [A [B [hA [hB eT]]]]].
have hB0 : B = 0 := @current_above_dimension R h2 m m.+1 (ltnSn m)
  (Full m) (hFull m) B.
by exists K; rewrite eT hB0 linear0 addr0.
Qed.

Variables (psi : X m -> X n) (g : X n -> X m).
Hypotheses (hPsi : @is_metric_lipschitz R (XT m) (XT n) (Full m) psi)
  (hG : @is_metric_lipschitz R (XT n) (XT m) (Full n) g).
Local Notation hPsiLocal := (metric_lipschitz_is_local hPsi).
Local Notation hGLocal := (metric_lipschitz_is_local hG).
Local Notation F := (fun x : X n => psi (g x)).
Local Notation i d := (fun (x : X d) (_ : True) => Logic.I).

(** Source for [nu_boundary_chart_image_rectifiable]: the chart
    composition psi o g in Federer 4.2.15, p. 413, takes a
    modular split, an actual integral flat current, through
    R^m. The first image is rectifiable in top degree and the
    second image preserves rectifiability by 4.1.24, p. 380. *)
Theorem nu_boundary_chart_image_rectifiable
    (hLocal : @is_locally_metric_lipschitz R (XT n) (XT n) (Full n) F)
    (T : C n m) (hT : Flat n m T) :
  GIF n m T -> Rect n m
    (@CurrentFlatLipschitzPushforward.value R h2 n n m (Full n) (Full n)
      (hFull n) (hFull n) F (i n) hLocal T hT).
Proof.
move=> hTI.
pose S := @CurrentFlatLipschitzPushforward.value R h2 n m m
  (Full n) (Full m) (hFull n) (hFull m) g (i n) hGLocal T hT.
pose hSF := (proj1
  (@CurrentFlatLipschitzPushforward.laws R h2 n m m (Full n) (Full m)
    (hFull n) (hFull m) g (i n) hGLocal T hT)).
have hSI := @nu_boundary_chart_push_integral_flat R h2 n m
  g hGLocal m T hT hTI.
have [K hK] := nu_boundary_chart_top_integral_flat_rectifiable hSI.
pose D := @current_lipschitz_compact_image R m n (Full m) (Full n)
  (hFull m) psi (i m) hPsiLocal K.
have eF := @current_flat_lipschitz_pushforward_composition R h2 n m n m
  (Full n) (Full m) (Full n) (hFull n) (hFull m) (hFull n)
  g psi (i n) (i m) hGLocal hPsiLocal T hT.
have e : @CurrentFlatLipschitzPushforward.value R h2 n n m
    (Full n) (Full n) (hFull n) (hFull n) F (i n) hLocal T hT =
  @CurrentFlatLipschitzPushforward.value R h2 m n m
    (Full m) (Full n) (hFull m) (hFull n) psi (i m) hPsiLocal S hSF.
  rewrite /S /hSF -eF.
  exact: current_flat_lipschitz_pushforward_data_independent.
rewrite e; exists D.
exact: (@rectifiable_current_lipschitz_pushforward R h2 m n m
  (Full m) (Full n) (hFull m) (hFull n) psi (i m) hPsiLocal K S hSF hK).
Qed.
End NuBoundaryChartImage.
