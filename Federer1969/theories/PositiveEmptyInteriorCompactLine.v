(** Federer (1969), 4.1.29, p. 386: choose an actual compact
    subset of the line with positive length and empty interior.
    The already proved existence witness of 2.9.18(1), p. 163,
    supplies the set. Only the existing scalar/Euclidean coordinate
    identification is transported here; no omitted example or new
    nowhere-dense-set construction is resumed. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness NormMetric RealMetricBackground
  EuclideanOneCoordinate EuclideanScalarLength EuclideanLebesgueDimensions
  LebesgueScalarMeasure NowhereDenseUP PositiveNowhereDenseCompact
  HomeomorphismUP SmoothCompactSet EuclideanLineEmptyInterior.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [positive_empty_interior_euclidean_compact_exists]:
    the actual K used in the compact-subset example of 4.1.29,
    p. 386. Its topology and measure are those of the original
    Euclidean line, with no positive-length or emptiness premise
    supplied by the caller. *)
Theorem positive_empty_interior_euclidean_compact_exists (R : realType) :
  exists K : smooth_compact_set
      (inner_norm_real_norm (@euclidean_inner_productP R 1%N))
      (fun _ : R_n R 1%N => True),
    (0 < @euclidean_lebesgue_measure R 1%N (smooth_compact_carrier K))%E /\
    @interior (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R 1%N)))
      (smooth_compact_carrier K) = set0.
Proof.
pose X := R_n R 1%N.
pose NX := inner_norm (@euclidean_inner_productP R 1%N).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R 1%N).
pose MX := real_norm_metric_space hNX.
pose M := [the metricType R of real_line_metric R].
pose e : M -> MX := fun t => @euclidean_one_embed R t.
pose p : MX -> M := fun x => @euclidean_one_project R x.
have hHomeomorphism := @euclidean_norm_line_homeomorphism R.
have hContinuous : continuous e := homeomorphism_continuous hHomeomorphism.
have [T [hCompact [hNowhere hPositive]]] :=
  @positive_length_nowhere_dense_compact_exists R.
pose B : set MX := e @` T.
have hBCompact : compact B.
  exact: (continuous_compact (continuous_subspaceT hContinuous) hCompact).
have hClosedT : closed T := compact_closed (@metric_hausdorff R M) hCompact.
have hDense := @closed_nowhere_dense_complement M T hClosedT hNowhere.
have hInterior : @interior MX B = set0.
  apply: funext=> x; apply: propext; split; last by move=> [].
  move=> hx.
  pose O : set M := e @^-1` @interior MX B.
  have hOpen : open O.
    exact: ((@continuousP M MX e).1 hContinuous
      (@interior MX B) (@open_interior MX B)).
  have hPoint : O (p x).
    change (@interior MX B (e (p x))).
    rewrite /e /p (@euclidean_one_projectK R x); exact: hx.
  have hNonempty : O !=set0 by exists (p x).
  have [t [ht hNotT]] := hDense O hNonempty hOpen.
  apply: hNotT.
  have hImage : B (e t) := @interior_subset MX B (e t) ht.
  have [u hu hEqual] := hImage.
  have hSame : u = t.
    apply: (can_inj (@euclidean_one_embedK R)); exact: hEqual.
  by rewrite -hSame.
have hProjection : (@euclidean_one_project R) @` B = T.
  apply: funext=> t; apply: propext; split.
  - move=> [x [u hu <-] <-].
    by rewrite /e (@euclidean_one_embedK R u).
  - move=> ht; exists (e t); last exact: euclidean_one_embedK.
    by exists t.
have hMeasure : @euclidean_lebesgue_measure R 1%N B =
    @lebesgue_scalar_measure R T.
  by rewrite euclidean_one_measure_scalar_image hProjection.
pose K := @Build_smooth_compact_set R X NX hNX (fun _ : X => True)
  B (fun _ _ => Logic.I) hBCompact.
exists K; split; last exact: hInterior.
change (0 < @euclidean_lebesgue_measure R 1%N B)%E.
by rewrite hMeasure.
Qed.
