(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    3.3 (def:push): the functionals Σ_ρ and τ_ρ are linear on
    K(R^{n+1}, Hom(R^{n+1}, R^{n+1})) and K(R^{n+1}, R^{n+1}). The text
    calls them linear functionals in 3.3 without comment; linearity
    follows from the integral identities of 3.4(2)
    ([hsys_3_4_2_Sigma], [hsys_3_4_2_tau]), the additivity and
    homogeneity of the integral (Federer 2.4.4(3)(4), p. 82,
    [real_total_integral_add], [real_total_integral_scale]) and the
    bilinearity of the inner products of R^{n+1} and of
    Hom(R^{n+1}, R^{n+1}) (Federer 1.7.1, p. 28, and 1.7.9, p. 35). Used
    in the proof of 4.6 (lem:lower-mass). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric
  RealMetricBackground GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm InnerProductUP HilbertFormCompactness
  InnerMetric HomInner EuclideanHomInnerCharts EuclideanLebesgueDimensions
  PartialFunctionUP MeasureUP MeasureRestriction MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic.
From Kolasinski2026 Require Import HsysNotation HsysWeakSolution
  HsysCompactMaps HsysPushSetting HsysPushMeasure HsysPushBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PushLinear.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heZ := (@coordinate_basisP R n.+1).
Local Notation hNZ := (inner_norm_real_norm hZ).
Local Notation hNZZ := (inner_norm_real_norm (hom_inner_productP hZ hZ heZ)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation KH := (@hsys_compact_maps R n.+1 _ _ hNZZ).
Local Notation KV := (@hsys_compact_maps R n.+1 _ _ hNZ).

Variables (u : X -> Z) (Du : X -> Hom X Z) (rho : R).
Hypothesis hP : hsys_push_hypotheses u Du rho.
Hypothesis hn2 : (2 <= n)%N.
Local Notation lam := (measure_restrict Leb (hsys_ball 0 rho)).

(** Source for [hlam]: Federer 2.1.2, p. 54: L^n ⌞ U(0, ρ) is a
    measure. *)
Let hlam : is_measure lam :=
  measure_restrict_is_measure (euclidean_lebesgue_is_measure R n) _.

(** Source for [hsys_Sigma_value_add]: Kolasiński (2026), 3.3: Σ_ρ is
    additive on K(R^{n+1}, Hom(R^{n+1}, R^{n+1})): the integrand of
    Σ_ρ(F_1 + F_2) is the sum of those of Σ_ρ(F_1) and Σ_ρ(F_2), which
    are summable by 3.4(2), and the integral is additive (Federer
    2.4.4(4), p. 82). *)
Lemma hsys_Sigma_value_add (F1 F2 : Z -> Hom Z Z) : KH F1 -> KH F2 ->
  hsys_Sigma_value u Du rho (fun y => F1 y + F2 y) =
    hsys_Sigma_value u Du rho F1 + hsys_Sigma_value u Du rho F2.
Proof.
move=> hF1 hF2.
have [i1 _] := hsys_3_4_2_Sigma hP hn2 hF1.
have [i2 _] := hsys_3_4_2_Sigma hP hn2 hF2.
have hs := real_total_integral_add hlam i1 i2.
apply: hsys_upper_integral_value; move: hs; congr is_measure_integral.
congr real_total_integrand; apply: funext => x.
by rewrite /euclidean_hom_inner_product
  (bilDl (inner_bilinear (hom_inner_productP hZ hZ heZ))).
Qed.

(** Source for [hsys_Sigma_value_scale]: Kolasiński (2026), 3.3: Σ_ρ is
    homogeneous on K(R^{n+1}, Hom(R^{n+1}, R^{n+1})) (Federer 2.4.4(3),
    p. 82). *)
Lemma hsys_Sigma_value_scale (c : R) (F : Z -> Hom Z Z) : KH F ->
  hsys_Sigma_value u Du rho (fun y => c *: F y) =
    c * hsys_Sigma_value u Du rho F.
Proof.
move=> hF; have [i _] := hsys_3_4_2_Sigma hP hn2 hF.
have hs := real_total_integral_scale hlam c i.
apply: hsys_upper_integral_value; move: hs; congr is_measure_integral.
congr real_total_integrand; apply: funext => x.
by rewrite /euclidean_hom_inner_product
  (bilZl (inner_bilinear (hom_inner_productP hZ hZ heZ))).
Qed.

(** Source for [hsys_Sigma_value_sub]: Kolasiński (2026), 3.3:
    Σ_ρ(F_1 - F_2) = Σ_ρ(F_1) - Σ_ρ(F_2) for F_1, F_2 in
    K(R^{n+1}, Hom(R^{n+1}, R^{n+1})). *)
Lemma hsys_Sigma_value_sub (F1 F2 : Z -> Hom Z Z) : KH F1 -> KH F2 ->
  hsys_Sigma_value u Du rho (fun y => F1 y - F2 y) =
    hsys_Sigma_value u Du rho F1 - hsys_Sigma_value u Du rho F2.
Proof.
move=> hF1 hF2.
have hF2' : KH (fun y => (-1) *: F2 y) := hsys_compact_maps_scale (-1) hF2.
have e : (fun y => F1 y - F2 y) = (fun y => F1 y + (-1) *: F2 y).
  by apply: funext => y; rewrite scaleN1r.
rewrite e hsys_Sigma_value_add // hsys_Sigma_value_scale //.
by rewrite mulN1r.
Qed.

Variables (h : R) (H : Z -> R).
Hypothesis hH : hsys_coefficient h H.

(** Source for [hsys_tau_value_add]: Kolasiński (2026), 3.3: τ_ρ is
    additive on K(R^{n+1}, R^{n+1}), by 3.4(2) and Federer 2.4.4(4),
    p. 82. *)
Lemma hsys_tau_value_add (g1 g2 : Z -> Z) : KV g1 -> KV g2 ->
  hsys_tau_value H u Du rho (fun y => g1 y + g2 y) =
    hsys_tau_value H u Du rho g1 + hsys_tau_value H u Du rho g2.
Proof.
move=> hg1 hg2.
have [i1 _] := hsys_3_4_2_tau hP hn2 hH hg1.
have [i2 _] := hsys_3_4_2_tau hP hn2 hH hg2.
have hs := real_total_integral_add hlam i1 i2.
apply: hsys_upper_integral_value; move: hs; congr is_measure_integral.
congr real_total_integrand; apply: funext => x.
by rewrite (bilDr (inner_bilinear hZ)) mulrDr.
Qed.

(** Source for [hsys_tau_value_scale]: Kolasiński (2026), 3.3: τ_ρ is
    homogeneous on K(R^{n+1}, R^{n+1}) (Federer 2.4.4(3), p. 82). *)
Lemma hsys_tau_value_scale (c : R) (g : Z -> Z) : KV g ->
  hsys_tau_value H u Du rho (fun y => c *: g y) =
    c * hsys_tau_value H u Du rho g.
Proof.
move=> hg; have [i _] := hsys_3_4_2_tau hP hn2 hH hg.
have hs := real_total_integral_scale hlam c i.
apply: hsys_upper_integral_value; move: hs; congr is_measure_integral.
congr real_total_integrand; apply: funext => x.
by rewrite (bilZr (inner_bilinear hZ)) /= mulrCA.
Qed.

End PushLinear.
