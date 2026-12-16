(** MK2, Corollary 3.17, equation (reach:energy).
    Differentiate the integrand of the graph energy along
    an affine variation of position and velocity. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP
  EuclideanHomOperator HomSpaceTopology FiniteCoordinates NormDifferentialUP
  NormDifferentialLocal NormDifferentialAffineLine NormHigherCurveDerivativeUP
  NormDifferentialBilinearProduct NormBilinearDifferentialAlgebra NormDifferentialDirectional
  NormDifferentialArithmetic RealCurveDerivativeUP.
From MK2 Require Import ReachGraphMetric ReachGraphEnergyIdentity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachGraphEnergyVariation.
Variables (R : realType) (m q : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation B := (Hom V V).
Local Notation X := (R_n R (m+q)).
Local Notation IP := (@euclidean_inner_product R m).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation NV := (inner_norm hV).
Local Notation NB := (@euclidean_operator_norm R m m).
Local Notation GV := (inner_norm_real_norm hV).
Local Notation GB := (@euclidean_operator_norm_is_norm R m m).
Local Notation NS := (fun z : R^o=> `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation G := (@mk2_graph_metric R m q).
Local Notation app := (fun (T : B) z=>T z).

Local Lemma graph_energy_operator_application_bilinear : bilinear app.
Proof.
split.
- move=> z c A M; by rewrite hom_addE hom_scaleE.
- move=> A; exact: hom_linear.
Qed.

Local Lemma graph_energy_operator_application_bound (T : B) (v : V) :
  NV (T v) <= 1*(NB T*NV v).
Proof. by rewrite mul1r; exact: (hom_operator_norm_bound hV hV (@coordinate_basisP R m)). Qed.

Local Lemma graph_energy_inner_product_bound u v : `|IP u v| <= 1*(NV u*NV v).
Proof. by rewrite mul1r; exact: inner_cauchy. Qed.

Lemma mk2_graph_energy_integrand_derivative (A : set V) (D : V -> Hom V W)
    (x u v w : V) (L : Hom V B) :
  has_norm_differential NV NB A (fun y=>G (D y)) x L ->
  has_real_curve_derivative
    (fun s : R=>IP (v+s*:w) (G (D (x+s*:u)) (v+s*:w))/2) 0
    (IP w (G (D x) v)+IP v (L u v)/2).
Proof.
move=> hG.
pose g t := G (D (x+t*:u)).
pose z (t : R^o) := v+t*:w.
pose E : set R^o := [set t | A (x+t*:u)].
have hStart : has_norm_differential NV NB A (fun y=>G (D y)) (x+0*:u) L.
  by rewrite scale0r addr0.
have hg := @norm_differential_along_affine_line R V B NV NB GV GB A
  (fun y=>G (D y)) x u 0 L hStart.
have hz := @norm_differential_restrict R R^o V NS NV setT E z 0
  (scalar_coefficient_linear_map w) (fun _ _=>Logic.I) (norm_differential_interior hg)
  (norm_affine_line_differential GV v w 0).
have hGz := @norm_differential_bilinear_product R R^o B V V NS NB NV NV GS GB GV GV
  app graph_energy_operator_application_bilinear 1 E g z 0
  (hom_comp L (scalar_coefficient_linear_map u)) (scalar_coefficient_linear_map w)
  ler01 graph_energy_operator_application_bound hg hz.
have hP := @norm_differential_bilinear_product R R^o V V R^o NS NV NV NS GS GV GV GS
  IP (inner_bilinear hV) 1 E z (fun t=>g t (z t)) 0 _ _ ler01
  graph_energy_inner_product_bound hz hGz.
have hHalf := norm_differential_scale GS GS (2:R)^-1 hP.
have hLim := norm_differential_directional_limit GS GS hHalf (1:R^o).
have hSym : IP v (G (D x) w)=IP w (G (D x) v).
  by rewrite !mk2_graph_metric_pairing (inner_symmetric (@euclidean_inner_productP R (m+q))).
pose c := IP w (G (D x) v)+IP v (L u v)/2.
have hAt : ((2:R)^-1 *: (norm_bilinear_product_linear_term (inner_bilinear hV)
    (z 0) (g 0 (z 0)) (scalar_coefficient_linear_map w)
    (norm_bilinear_product_linear_term graph_energy_operator_application_bilinear
      (g 0) (z 0) (hom_comp L (scalar_coefficient_linear_map u))
      (scalar_coefficient_linear_map w)))) 1 = c.
  rewrite hom_scaleE !/norm_bilinear_product_linear_term /g /z !scale0r !addr0.
  change ((2:R)^-1 * (IP ((1:R)*:w) (G (D x) v)+
     IP v (L ((1:R)*:u) v+G (D x) ((1:R)*:w)))=c).
  rewrite !scale1r (bilDr (inner_bilinear hV)) hSym /c.
  have hTwo : (2:R)^-1 * 2 = 1 by rewrite mulVf ?pnatr_eq0.
  nra.
move=> eps he.
have [delta [hd hB]] := hLim eps he.
exists delta; split; first exact hd.
move=> s hs.
have hNear := hB s hs.
rewrite hAt in hNear.
rewrite add0r.
change (is_true (`|s^-1 * ((2:R)^-1 * IP (z (0+s*1)) (g (0+s*1) (z (0+s*1)))
  -(2:R)^-1 * IP (z 0) (g 0 (z 0)))-c| < eps)) in hNear.
by move: hNear; rewrite mulr1 add0r [((2:R)^-1*IP (z s) (g s (z s)))]mulrC
  [((2:R)^-1*IP (z 0) (g 0 (z 0)))]mulrC [s^-1*_]mulrC.
Qed.
End ReachGraphEnergyVariation.
