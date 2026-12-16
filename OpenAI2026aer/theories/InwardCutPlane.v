(** OpenAI (2026), Lemma 8.1. The normal displacement test on a cell. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  TangentConeUP MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardProjectionContinuity AllardFiniteSecondFundamentalForm.
From MK2 Require Import HeightCurvatureSecondForm.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral.

From Federer Require Import TensorUP HomNormBound InnerCauchy InnerNormInequalities
  HomInnerCoordinates.
From Allard Require Import AllardOrthogonalProjectors AllardFiniteTangentProjector
  AllardFiniteMeanCurvature.
From MK2 Require Import HeightNearestIdentity.
From OpenAI2026aer Require Import TiltBlock TiltSpectrum ShapeTrace NormalTrace
  ReferenceWeight InwardCutCost.
From Federer Require Import Bilinear.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardCutPlane.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable S : set X.
Variable U : set X.
Variable k : R.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation F := (fun z : L => p (pos z)).
Hypothesis tube : @aer_nearest_tube R n m S U k.
Variable Xi : E -> J.
Variable D : E -> H.
Local Notation h := (@aer_mean_field R n Xi).
Local Notation dn := (@aer_normal_derivative R n m S D).
Variable curved : bool.
Local Notation G := (projection_grassmann R n m).
Local Notation basis := (@coordinate_basisP R n).
Local Notation P T := (set_val (T : G) : Hom E E).
Local Notation IP := (hom_inner hB hB basis).
Local Notation HS := (hom_norm hB hB basis).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation z := (fun x : X => x-p x).
Local Notation surface := (aer_tube_manifold tube).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation wt := (@aer_tube_weight R n m S U Xi D curved).
Local Notation normd := (fun y => `|(dn y : HN)|).
Local Notation curvature := (fun y => N (h y)+normd y).
Local Notation T := (fun v : L => (inc v).2).
Local Notation Q := (fun v : L => P (T v)).
Hypotheses (mn : (m <= n)%N) (tensor : @aer_reference_tensor R n m S Xi).
Variables (B0 C l b r : R).
Hypotheses (bn : 0 <= B0) (cn : 0 <= C) (range : 0 < l <= 1)
  (wide : l <= r) (small : 4*k*b <= 1).
Local Notation u := (b/l).
Local Notation cost := (aer_inward_cut_cost m%:R k B0 C).


(** Source for [aer_inward_cut_plane]: blueprint eq:in:localdensity
    and eq:ce:normaltrace. The displacement is normal at the
    foot point. Its projection into the given plane is therefore
    bounded by the distance of the two projectors times the
    height. *)
Theorem aer_inward_cut_plane (v : L) (Y : H) (D0 : Hom E R^o) (a w : R) :
  has_norm_differential N N U p (pos v) Y ->
  0 <= w <= 1 -> 0 <= a <= 1 -> a <= w^+2 ->
  (forall y, `|D0 y|*r <= C*w*N y) ->
  N (z (pos v)) <= b -> curvature (F v) <= B0*b ->
  a*tilt v+a*wt v <=
    4*(w^+2*IP (Id-Y) (Q v)+D0 (Q v (z (pos v))))+cost*u^+2.
Proof.
move=> diff wx test inner derivative height high.
have ux : U (pos v) := set_valP v.
have sy := aer_tube_range tube ux.
have [sf form] := @allard_2_5_1_local_second_fundamental_form R n m S (F v) surface sy.
have mean := @aer_mean_field_value R n m S Xi mn surface tensor (F v) sy.
have trace := aer_normal_trace tube ux (T v) diff form mean.
pose A := aer_tangent_plane surface sy.
pose D1 := HS (P A-Q v).
have dist : D1^+2 = 2*tilt v.
  by rewrite /aer_tube_tilt aer_tilt_distance mulrC divfK ?pnatr_eq0.
have zero : P A (z (pos v)) = 0 :=
  mk2_height_normal_in_projector_kernel surface sy (aer_tube_normal tube ux).
have op := @hom_norm_vector_bound R E E B B hB hB n _ basis (P A-Q v) (z (pos v)).
rewrite (linB (hom_eval_linear _)) zero sub0r inner_normN in op.
have dn0 : 0 <= D1 := inner_norm_nonnegative _ _.
have dn1 := normr_ge0 (dn (F v) : HN).
have hn := inner_norm_nonnegative hB (h (F v)).
have zn := inner_norm_nonnegative hB (z (pos v)).
have bp := le_trans zn height.
have [lp cap] := andP range.
have bu : b <= u by rewrite ler_pdivlMr //; exact (ler_piMr bp cap).
have vu := le_trans height bu.
have hn0 := le_trans high (ler_wpM2l bn bu).
have hh : N (h (F v)) <= B0*u by apply: (le_trans _ hn0); rewrite lerDl.
have hc := lerXn2r 2 hn (le_trans hn hh) hh.
rewrite exprMn in hc.
have ck := mulr_ge0 (ler0n R 4) (aer_tube_curvature tube).
have close := le_trans (ler_wpM2l ck height) small.
have mix : `|D0 (Q v (z (pos v)))| <= C*w*D1*u.
  have qv := le_trans op (ler_wpM2l dn0 height).
  have le := le_trans (ler_wpM2l (normr_ge0 _) wide) (derivative (Q v (z (pos v)))).
  rewrite mulrA ler_pdivlMr //.
  apply: (le_trans le).
  by rewrite -[leRHS]mulrA; exact (ler_wpM2l (mulr_ge0 cn (andP wx).1) qv).
have ref := @aer_inward_cut_reference R B0 (N (z (pos v))) (N (h (F v)))
  (normd (F v)) u curved zn hn dn1 vu hn0.
exact (@aer_inward_cut_pointwise R m%:R k B0 C (tilt v) w (N (z (pos v))) (N (h (F v)))
  _ _ D1 u _ (wt v) a (ler0n R m) (aer_tube_tilt_nonnegative tube v) wx test inner close
  (lerXn2r 2 zn (le_trans zn vu) vu) hc (inner_cauchy hB _ _) trace dist mix
  (@aer_tube_weight_nonnegative R n m S U Xi D curved v) ref).
Qed.
End InwardCutPlane.
