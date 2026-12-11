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
From Federer Require Import NormDifferentialLinear.
From GT2001 Require Import SobolevWeakFiniteSum.
From Giusti2003 Require Import BoundaryActualCoefficientProduct.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryOrthogonalHessianFormula.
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
Hypotheses (hF : forall l, L (mu U) (f l))
  (hW : forall i l, L (mu U) (W i l) /\
    @has_weak_derivative R m U hU 1%N (gt_one_coordinate_multiindex i) (f l) (W i l)).
Local Notation wd i f1 f2 := (@has_weak_derivative R m P hP 1%N (gt_one_coordinate_multiindex i) f1 f2).

Theorem giusti_10_63_orthogonal_hessian_formula i l :
  let U0 x := \sum_o Q (e l) o*(\sum_d W d o (Q x)*Q (e i) d) in
  L (mu P) U0 /\ wd i (fun x => F x (e l) j) U0.
Proof.
move=> U0; subst U.
pose c o := Q (e l) o.
pose value o x := c o*f o (Q x).
pose v o x := dot ([ffun d => W d o (Q x)]) (Q (e i)).
pose grad o x := c o*v o x.
have hQN : NX (Q (e l)) = 1.
  have h := @orthogonal_map_norm R X X dot dot hX hX (hom_as_linear Q) hQ (e l).
  by change (NX (Q (e l))=NX (e l)) in h; rewrite h coordinate_basis_inner_norm.
have hC o : `|c o| <= 1.
  have h := @euclidean_coordinate_norm_bound R m o (Q (e l)).
  by rewrite hQN in h.
have hTerm o : L (mu P) (value o) /\ L (mu P) (grad o) /\ wd i (value o) (grad o).
  have [hU0 [hV0 [_ hW0]]] := @giusti_10_3_orthogonal_scalar_weak_pullback R m Q hQ P hP hPM hU hUM
    mass hm0 hmE (f o) (fun d => W d o) (hF o) (fun d => hW d o) i.
  have hDiff x (hx : P x) : has_norm_differential NX (fun z : R^o => `|z|) P (fun _ => c o) x 0.
    exact: (@norm_differential_constant R X R^o NX (fun z : R^o => `|z|)
      (inner_norm_real_norm hX) (@scalar_absolute_value_norm R) P x (c o) (@hP x hx)).
  have h := @giusti_10_13_actual_coefficient_weak_product R m P hP hPM i
    (fun _ => c o) (fun x => f o (Q x)) (v o) (fun _ => 0) 1 0 mass
    ler01 (lexx 0) hm0 hmE (fun _ _ => hC o)
    ltac:(by move=> x y _ _; rewrite subrr normr0 mul0r) hDiff hU0 hV0 hW0.
  have he : (fun x => c o*v o x+(0:Hom X R^o) (e i)*f o (Q x)) = grad o.
    by apply: funext=> x; rewrite hom_zeroE mul0r addr0.
  by rewrite he in h.
have [_ [hLp hD]] := @gt_7_3_finite_weak_sum R m P hP 2 mass ltac:(by rewrite ltr1n)
  hm0 hmE i 'I_m value grad hTerm.
have eGrad : (fun x => \sum_o grad o x) = U0.
  apply: funext=> x; apply: eq_bigr=> o _.
  rewrite /grad /v /euclidean_inner_product.
  congr (_*_).
  by apply: eq_bigr=> d _; rewrite ffunE.
rewrite eGrad in hLp hD.
split; first exact hLp.
apply: (@giusti_10_3_weak_derivative_almost_agreement R m P hP hPM 1%N
  (gt_one_coordinate_multiindex i) _ _ _ _ hD).
- apply: (@measure_almost_everywhere_mono R T (mu P) (hm P) _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb P))=> x _.
  change ((\sum_o value o x)=F x (e l) j).
  have hInv := @euclidean_orthogonal_adjoint_cancel R m Q hQ.
  have h : hom_comp (F_Q (Q x)) Q=F x.
    by apply: hom_ext=> y; rewrite !hom_compE !hInv.
  rewrite -h hom_compE.
  pose p := hom_comp (@field_coordinate_functional R k j) (F_Q (Q x)).
  change ((\sum_o Q (e l) o * p (e o))=p (Q (e l))).
  rewrite -{2}(@euclidean_coordinate_expansion R m (Q (e l))) (linear_sum (hom_as_linear p)).
  apply: eq_bigr=> o _.
  change (Q (e l) o * p (e o)=p (Q (e l) o*:e o)).
  by rewrite (linZ (hom_linear p)).
by apply: (@measure_almost_everywhere_mono R T (mu P) (hm P) _ _ _
  (@measure_restrict_almost_everywhere_set R T Leb hLeb P))=> x _.
Qed.
End BoundaryOrthogonalHessianFormula.
