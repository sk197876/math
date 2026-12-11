(** Federer (1969), 5.2.3, p. 534: strong ellipticity
    implies the pointwise Legendre inequality with the same
    constant. The thin reference tests use the direction of
    the covector, following the 5.1.10 argument cited there. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import Hom TensorUP Bilinear BilinearDiagonal GrassmannAbbreviations
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanRankOneInner
  InnerProductUP InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness
  RealNormUP NormMetric NormClassOneUP NormClassZeroArithmetic NormClassZeroBilinear
  NormClassZeroScalarProduct NormClassZeroTopology NormBoundedBilinearUP NormOpenDomainLaws
  NormRegularity SmoothCompactSet NormCompactScalarSummability MetricClosedBalls
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  CurrentMapDifferential SymmetricForms MeasureIntegralUP SummableRealFunctionUP
  SummableRealArithmetic RealTotalCharacteristicBounds EllipticSystemForms
  EllipticCompactEnergy EllipticTestGradient EllipticThinReferenceTest
  EllipticDirectionalSqueeze EllipticThinPullback EllipticThinTestLimit EllipticRankOneBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section LegendreNecessity.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation B := (@euclidean_inner_product R m).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation N := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GR := (@scalar_absolute_value_norm R).
Local Notation NR := (fun a : R^o => `|a|).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variable A : S_m H R^o 2.
Variable c : R.
Hypothesis hStrong : is_strong_ellipticity_bound A c.
Local Notation a := (elliptic_form_value A).
Local Notation defect := (fun u v => a u v - c * Q u v).

(** Source for [elliptic_legendre_defect_bound]: the difference
    between the coefficient and the asserted rank-one bound in
    Federer 5.2.3, p. 534, is a bounded symmetric bilinear form. *)
Local Lemma elliptic_legendre_defect_bound :
  is_symmetric_bilinear defect /\ norm_bounded_bilinear N N NR defect.
Proof.
have hA := elliptic_form_symmetric_bilinear A.
have hQ := inner_bilinear hH.
have hS : @TensorUP.bilinear R H H R^o defect.
  split.
  - move=> y l x z.
    rewrite (bilDl hA.1) (bilZl hA.1) (bilDl hQ) (bilZl hQ).
    change (l * a x y + a z y - c * (l * Q x y + Q z y) =
      l * (a x y - c * Q x y) + (a z y - c * Q z y)); ring.
  - move=> y l x z.
    rewrite (bilDr hA.1) (bilZr hA.1) (bilDr hQ) (bilZr hQ).
    change (l * a y x + a y z - c * (l * Q y x + Q y z) =
      l * (a y x - c * Q y x) + (a y z - c * Q y z)); ring.
split.
- split; first exact: hS.
  by move=> u v; rewrite (hA.2 u v) (inner_symmetric hH u v).
split; first exact: hS.
have [_ [M [hM hBound]]] := elliptic_constant_form_bilinear_bound A.
exists (M + `|c|); split; first exact: addr_ge0 hM (normr_ge0 c).
move=> u v; apply: le_trans (ler_normB _ _) _.
rewrite normrM.
have hC := ler_wpM2l (normr_ge0 c) (inner_cauchy hH u v).
have hAdd := lerD (hBound u v) hC.
nra.
Qed.

(** Source for [elliptic_legendre_on_unit_direction]: Federer
    5.2.3, p. 534, first proved for a unit source direction.
    The chosen compact test has positive longitudinal square
    integral, and the transverse contributions disappear in
    the limit of the squeezed tests. *)
Lemma elliptic_legendre_on_unit_direction (e : X) (y : Y) :
  B e e = 1 -> 0 <= defect (euclidean_rank_one_hom e y) (euclidean_rank_one_hom e y).
Proof.
move=> he.
have [theta [h [K [hTest [hOff [hCont [h0 [hHOff hRank]]]]]]]] :=
  @elliptic_thin_reference_test R m k e y he.
pose hm := euclidean_lebesgue_is_measure R m.
pose z := euclidean_rank_one_hom e y.
pose P := euclidean_rank_one_hom e e.
pose D := @current_map_differential R m k setT theta.
pose w (x : X) := D x - h x *: z.
have hSum G := @norm_compact_scalar_summable R X NX GX mu hm
  (@euclidean_distribution_measure_borel R m) (@euclidean_distribution_measure_compact_finite R m) K G.
have hSqCont : norm_class_zero NX NR setT (fun x => h x ^+ 2).
  have hProduct := @norm_class_zero_scalar_product R X R^o NX NR GR setT h h hCont hCont.
  have hE : (fun x => h x * h x) = (fun x => h x ^+ 2) by apply: funext=> x; rewrite expr2.
  by rewrite -hE.
have hSqOff x : ~ smooth_compact_carrier K x -> h x ^+ 2 = 0.
  by move=> hx; rewrite hHOff // expr0n.
have [g hg] := hSum (fun x => h x ^+ 2) hSqCont hSqOff.
have hgPos : 0 < g.
  have hHalf : (0 < 1 / 2 :> R) by rewrite divr_gt0 // ltr0n.
  have [r [hr hNear]] := @norm_class_zero_local_control R X R^o NX NR GX
    setT h 0 _ hCont Logic.I hHalf.
  pose J := [set x : NT | mdist (0 : NT) x < r].
  have hJ : @open NT J := @metric_open_ball_open R NT 0 r.
  have h0J : J 0 by rewrite /J /= mdistxx.
  have hPos := @euclidean_distribution_measure_open_positive R m J 0 hJ h0J.
  have hMeas := @euclidean_distribution_measure_open R m J hJ.
  have hQuarter : (0 < 1 / 4 :> R) by rewrite divr_gt0 // ltr0n.
  have hLower := @real_total_integral_level_lower_bound R T mu hm J
    (fun x => h x ^+ 2) g%:E (1/4) hMeas hQuarter hg (fun x => sqr_ge0 (h x)).
  have hOn (x : T) : J x -> 1 / 4 <= h x ^+ 2.
    move=> hx.
    have hNearZero : NX (x - 0) < r.
      change (is_true (NX (0 - x) < r)) in hx.
      by rewrite -opprB inner_normN.
    have hNearX := (hNear x hNearZero).2.
    rewrite h0 ltr_norml in hNearX.
    have [h1 h2] := andP hNearX.
    nra.
  have hv := hLower hOn.
  have hE : (0 < (1 / 4 : R)%:E)%E by rewrite lte_fin.
  have hPosM := mule_gt0 hE hPos.
  by have := lt_le_trans hPosM hv; rewrite lte_fin.
have hKInner := continuous_compact
  (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m)) (smooth_compact_is_compact K).
change (@compact T ((fun x : X => x) @` smooth_compact_carrier K)) in hKInner.
rewrite image_id in hKInner.
have hDOff := @elliptic_test_gradient_support R m k theta _ hKInner hOff.
change (forall x, ~ smooth_compact_carrier K x -> D x = 0) in hDOff.
have hGrad := elliptic_gradient_hilbert_continuous (hTest.1 1%N).
have hFull (x : X) (_ : setT x) := @norm_full_domain_interior R X NX x.
have hZ : norm_class_zero NX N setT (fun _ : X => z) :=
  @norm_class_zero_constant R X H NX N GH setT z hFull.
have hLong := @norm_class_zero_scalar_product R X H NX N GH setT h (fun _ => z) hCont hZ.
have hW : norm_class_zero NX N setT w := norm_class_zero_subtract GH hGrad hLong.
have hWOff x : ~ smooth_compact_carrier K x -> w x = 0.
  by move=> hx; rewrite /w hDOff // hHOff // scale0r subrr.
have [hS hB] := elliptic_legendre_defect_bound.
have hCrossCont := @norm_class_zero_bilinear R X H H R^o NX N N NR GH GH GR
  defect hB setT (fun _ => z) w hZ hW.
have hHCross := @norm_class_zero_scalar_product R X R^o NX NR GR setT
  h (fun x => defect z (w x)) hCont hCrossCont.
have hHCrossOff x : ~ smooth_compact_carrier K x -> h x * defect z (w x) = 0.
  by move=> hx; rewrite hHOff // mul0r.
have [p hp] := hSum _ hHCross hHCrossOff.
have hSmall := @norm_class_zero_bilinear R X H H R^o NX N N NR GH GH GR
  defect hB setT w w hW hW.
have hSmallOff x : ~ smooth_compact_carrier K x -> defect (w x) (w x) = 0.
  by move=> hx; rewrite hWOff // (bil0l hS.1).
have [q hq] := hSum _ hSmall hSmallOff.
apply: (@elliptic_rank_one_limit_from_squeezed_energy R T H defect hS mu hm z h w g p q hgPos hg hp hq).
move=> t ht.
have ht0 : t != 0 by rewrite gt_eqF.
have htInv0 : t^-1 != 0 by rewrite invr_eq0.
pose L := elliptic_directional_scale e t^-1.
pose J := elliptic_directional_scale e t.
have hLJ : cancel L J.
  move=> x.
  by rewrite /L /J (elliptic_directional_scale_comp he) mulfV //
    elliptic_directional_scaleE subrr mul0r scale0r addr0.
have hJL : cancel J L := elliptic_directional_scale_cancel he ht0.
have [s [hs hs0]] := @elliptic_linear_pullback_nonnegative_energy R m k theta L J hLJ hJL A c hTest hStrong.
have hScale := real_total_integral_scale hm (t ^+ 2) hs.
exists (t ^+ 2 * s); split; last exact: mulr_ge0 (sqr_ge0 t) hs0.
have hEq : (fun x : T => defect (h x *: z + t *: w x) (h x *: z + t *: w x)) =
    (fun x : T => t ^+ 2 * (let G := hom_comp (D x) L in a G G - c * N G ^+ 2)).
  apply: funext=> x.
  have hDX := @elliptic_thin_normalized_derivative R m k e t (D x) ht0.
  have hRankX : hom_comp (D x) P = h x *: z := hRank x.
  rewrite hRankX in hDX.
  rewrite /w -hDX (bilinear_diagonal_scale hS.1) inner_norm_sqr.
  reflexivity.
by rewrite hEq.
Qed.

(** Source for [elliptic_legendre_necessity]: the rank-one
    lower bound in Federer 5.2.3, p. 534, with the original
    coefficient c and both Euclidean lengths. *)
Theorem elliptic_legendre_necessity (v : X) (y : Y) :
  c * (NX v) ^+ 2 * (inner_norm (@euclidean_inner_productP R k) y) ^+ 2 <=
  a (euclidean_rank_one_hom v y) (euclidean_rank_one_hom v y).
Proof.
case: (eqVneq v 0)=> [->|hv].
- have hZ : euclidean_rank_one_hom (0 : X) y = 0.
    apply: hom_ext=> x; rewrite hom_zeroE.
    change (B x 0 *: y = 0).
    by rewrite (bil0r (inner_bilinear hX)) scale0r.
  by rewrite hZ inner_norm0 expr0n // !mulr0 !mul0r (bil0l (elliptic_form_symmetric_bilinear A).1).
pose n := NX v.
have hn : 0 < n by rewrite /n inner_norm_gt0.
have hn0 : n != 0 by rewrite gt_eqF.
pose e := n^-1 *: v.
have heN : NX e = 1.
  rewrite /e (inner_normZ hX) normfV (ger0_norm (ltW hn)).
  change (n^-1 * n = 1).
  by rewrite mulVf.
have he : B e e = 1.
  by rewrite -(@inner_norm_sqr R X B hX e) heN expr1n.
have h := @elliptic_legendre_on_unit_direction e y he.
have hRank : euclidean_rank_one_hom v y = n *: euclidean_rank_one_hom e y.
  apply: hom_ext=> x; rewrite hom_scaleE.
  change (B x v *: y = n *: (B x e *: y)).
  by rewrite /e (bilZr (inner_bilinear hX)) scalerA mulrA mulfV // mul1r.
rewrite -mulrA -elliptic_rank_one_norm_squared hRank.
rewrite inner_normZ (ger0_norm (ltW hn)) exprMn
  (bilinear_diagonal_scale (elliptic_form_symmetric_bilinear A).1).
rewrite mulrCA; apply: (ler_wpM2l (sqr_ge0 n)).
by move: h; rewrite subr_ge0 inner_norm_sqr.
Qed.
End LegendreNecessity.
