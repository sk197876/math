(** Giusti (2003), section 8.5 and Theorem 10.3. Recover the
    weak derivatives of the original gradient from those in the
    orthogonal coordinates of the boundary neighbourhood. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanOrthogonalAdjointInverse
  EuclideanRectangularAdjoint OrthogonalMaps FiniteCoordinates FieldCoordinateFunctional
  EuclideanCoordinateTopology EuclideanCoordinateMetric SphereIntegralParametric
  InnerNorm InnerMetric Bilinear HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  TotalScalarLpUP TotalScalarLpFiniteSeminorm SummableRealFunctionUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryWeakDerivativeAgreement BoundaryTangentialGradientMoment.
From Giusti2003 Require Import BoundaryOrthogonalScalarWeakDerivative.
From Giusti2003 Require Import BoundaryPhysicalGradientProduct.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryOrthogonalPhysicalGradient.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation e := (@coordinate_basis R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable Q : Hom X X.
Hypothesis hQ : is_orthogonal_map dot dot (hom_as_linear Q).
Local Notation inv := (euclidean_rectangular_adjoint Q).
Local Notation q := (hom_as_linear Q : T -> T).
Variables P U : set T.
Hypotheses (hP : forall x, P x -> norm_domain_interior NX P x)
  (hPM : measure_measurable Leb P).
Hypotheses (hUeq : q @` P = U) (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb U).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I gamma F a := (is_measure_integral gamma (real_total_integrand F) a%:E).
Local Notation L gamma := (total_scalar_lp gamma (2:R)%:E).
Local Notation N gamma := (finite_total_scalar_lp_norm gamma (2:R)%:E).
Variable mass : R.
Hypotheses (hm0 : 0 <= mass) (hmE : mu P setT=mass%:E).
Variable F : X -> H.
Local Notation F_Q := (fun x => hom_comp (F (inv x)) inv).
Variable j : 'I_k.
Local Notation f l := (fun x => F_Q x (e l) j).
Variable W : 'I_m -> 'I_m -> X -> R.
Variable B : R.
Hypotheses (hF : forall l, L (mu U) (f l))
  (hW : forall i l, L (mu U) (W i l) /\
    @has_weak_derivative R m U hU 1%N (gt_one_coordinate_multiindex i) (f l) (W i l) /\
    (N (mu U) (W i l))^+2 <= B).

Theorem giusti_10_3_orthogonal_physical_gradient_component i l :
  exists w : X -> R, L (mu P) w /\
    @has_weak_derivative R m P hP 1%N (gt_one_coordinate_multiindex i) (fun x => F x (e l) j) w /\
    exists b, I (mu P) (fun x => (w x)^+2) b /\
      0 <= b <= 2*(m%:R)^+3*B.
Proof.
subst U.
have eConst (z : R) : (\sum_(a < m) z) = m%:R * z.
  by rewrite sumr_const card_ord mulr_natl.
pose a j0 (_ : X) := Q (e l) j0.
pose u j0 x := f j0 (Q x).
pose v j0 x := dot ([ffun j1 => W j1 j0 (Q x)]) (Q (e i)).
have hP0 j0 := @giusti_10_3_orthogonal_scalar_weak_pullback R m Q hQ P hP hPM hU hUM
  mass hm0 hmE (f j0) (fun s => W s j0) (hF j0) (fun s => conj (hW s j0).1 (hW s j0).2.1) i.
have hM j0 : exists b, I (mu P) (fun x => (v j0 x)^+2) b /\ b <= m%:R * B.
  have [b [hb hB]] := (hP0 j0).2.2.1.
  exists b; split; first exact: hb.
  apply: le_trans (andP hB).2 _.
  rewrite -eConst; apply: ler_sum=> s _.
  exact: (hW s j0).2.2.
have [r hr] := choice hM.
pose t j0 := (N (mu P) (u j0))^+2.
have ht j0 : I (mu P) (fun x => (u j0 x)^+2) (t j0).
  exact: (@giusti_10_3_scalar_lp_quadratic_moment R T (mu P) (hm P) _ (hP0 j0).1).1.
have hQN : NX (Q (e l)) = 1.
  have h := @orthogonal_map_norm R X X dot dot hX hX (hom_as_linear Q) hQ (e l).
  by change (NX (Q (e l)) = NX (e l)) in h; rewrite h coordinate_basis_inner_norm.
have hAb j0 x : P x -> Num.norm (a j0 x) <= 1.
  move=> _; have h := @euclidean_coordinate_norm_bound R m j0 (Q (e l)).
  by rewrite hQN in h.
have hAl j0 x y : P x -> P y -> Num.norm (a j0 x-a j0 y) <= 0*NX (x-y).
  by move=> _ _; rewrite /a subrr normr0 mul0r.
have [w [hw [hDw [b [hb hB]]]]] :=
  @giusti_10_3_physical_gradient_product_sum R m P hP hPM mass hm0 hmE i 'I_m a u v 1 0
    ler01 (lexx 0) hAb hAl r t (fun j0 => conj (hP0 j0).1 (conj (hP0 j0).2.1 (hP0 j0).2.2.2))
    (fun j0 => conj (hr j0).1 (ht j0)).
exists w; split=> //; split.
- apply: (@giusti_10_3_weak_derivative_almost_agreement R m P hP hPM 1%N
    (gt_one_coordinate_multiindex i) (fun x => \sum_j0 a j0 x*u j0 x) (fun x => F x (e l) j) w w hDw).
  - apply: (@measure_almost_everywhere_mono R T (mu P) (hm P) _ _ _
      (@measure_restrict_almost_everywhere_set R T Leb hLeb P))=> x _.
    change ((\sum_j0 a j0 x*u j0 x) = F x (e l) j).
    have hInv := @euclidean_orthogonal_adjoint_cancel R m Q hQ.
    have h : hom_comp (F_Q (Q x)) Q = F x.
      by apply: hom_ext=> y; rewrite !hom_compE !hInv.
    rewrite -h hom_compE.
    pose p := hom_comp (@field_coordinate_functional R k j) (F_Q (Q x)).
    change ((\sum_j0 Q (e l) j0 * p (e j0)) = p (Q (e l))).
    rewrite -{2}(@euclidean_coordinate_expansion R m (Q (e l))) (linear_sum (hom_as_linear p)).
    apply: eq_bigr=> j0 _.
    change (Q (e l) j0 * p (e j0) = p (Q (e l) j0*:e j0)).
    by rewrite (linZ (hom_linear p)).
  apply: (@measure_almost_everywhere_mono R T (mu P) (hm P) _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb P))=> x _; reflexivity.
exists b; split=> //.
have /andP[hb0 hbB] := hB.
rewrite hb0; apply: le_trans hbB _.
rewrite expr1n expr0n // mul1r mul0r addr0 card_ord.
have hSum : (\sum_j0 r j0) <= m%:R*(m%:R * B).
  rewrite -eConst; apply: ler_sum=> j0 _.
  exact: (hr j0).2.
have e0 : 2*(m%:R)^+3*B = 2* m%:R*(m%:R*(m%:R * B)) by ring.
rewrite e0.
exact: (@ler_wpM2l R (2* m%:R) (mulr_ge0 (ler0n R 2) (ler0n R m)) _ _ hSum).
Qed.
End BoundaryOrthogonalPhysicalGradient.
