(** Giusti (2003), Theorem 10.3, p. 353, (10.12).
    The right-hand side of the equation for the normal-normal second
    derivative contains the load, the first gradient and only second
    partials with a tangential index. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanCoordinateHom EuclideanHomInnerCharts SphereIntegralParametric GradientKernelConvolution InnerNorm InnerNormInequalities
  HilbertFormCompactness RealNormUP NormMetric SymmetricForms SymmetricOperatorNorm
  FiniteCoordinates EllipticSystemForms EllipticSymbolOperator EllipticFiniteTestIntegrals
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralUniqueness
  MeasurableFunctionUP PartialFunctionBasic SummableRealFunctionUP SummableRealArithmetic.
From Giusti2003 Require Import BoundaryNormalEstimate.
From Giusti2003 Require Import BoundaryNormalLoadBound.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryNormalSecondEstimate.
Variables (R : realType) (S : choiceType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NH := (inner_norm hH).
Local Notation NY := (inner_norm hY).
Local Notation YN := (real_norm_metric_space (inner_norm_real_norm hY)).
Local Notation normA := (symmetric_operator_norm (inner_norm_real_norm hH).1 (fun z : R^o => `|z|)).
Local Notation e := (@coordinate_basis R n.+1).
Variable mu : set S -> \bar R.
Hypothesis hm : is_measure mu.
Variable A : S -> S_m H R^o 2.
Variable W : 'I_n.+1 -> 'I_n.+1 -> S -> Y.
Variable load : S -> Y.
Variable G : S -> H.
Variable DA : 'I_k -> ('I_n.+1 * 'I_n.+1 * 'I_k)%type -> S -> R.
Local Notation derivative_sum j x := (\sum_(i < n.+1) \sum_(l < n.+1) \sum_(b < k)
  DA j (i,l,b) x * G x (e l) b).
Local Notation corrected := (fun x : S => [ffun j : 'I_k => load x j - derivative_sum j x]).
Local Notation rhs := (@giusti_10_3_normal_equation_rhs R S n k A W corrected).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation d_count := (((n.+1*n.+1*k)%N)%:R : R).
Local Notation w_count := (((n*k+n*n.+1*k)%N)%:R : R).

Definition giusti_10_3_tangential_second_square x :=
  \sum_(i < n.+1) \sum_(l < n.+1) \sum_(b < k)
    if (i == ord0) && (l == ord0) then 0 else (W i l x b)^+2.

Local Notation Q := giusti_10_3_tangential_second_square.

Lemma giusti_10_3_tangential_second_square_nonnegative x : 0 <= Q x.
Proof.
apply: sumr_ge0=> i _; apply: sumr_ge0=> l _; apply: sumr_ge0=> b _.
by case: ((i == ord0) && (l == ord0)); rewrite ?sqr_ge0 ?lexx.
Qed.

Lemma giusti_10_3_tangential_second_entry_bound x i l b :
  i <> ord0 \/ l <> ord0 -> `|W i l x b| <= Num.sqrt (Q x).
Proof.
move=> h.
pose F (i l : 'I_n.+1) (b : 'I_k) := if (i == ord0) && (l == ord0) then 0 else (W i l x b)^+2.
have hF i0 l0 b0 : 0 <= F i0 l0 b0 by rewrite /F; case: (_ && _); rewrite ?sqr_ge0 ?lexx.
have hThis : F i l b = (W i l x b)^+2.
  rewrite /F; case: h=> /eqP /negbTE h; by rewrite h ?andbF.
have hTerm (I : finType) (f : I -> R) j :
    (forall y, 0 <= f y) -> f j <= \sum_y f y.
  move=> hPos; rewrite (bigD1 j) //= lerDl.
  by apply: sumr_ge0=> y _; exact: hPos y.
rewrite -(ler_sqr (normr_ge0 _) (@sqrtr_ge0 R (Q x))) sqr_sqrtr ?giusti_10_3_tangential_second_square_nonnegative //.
rewrite -normrX (ger0_norm (sqr_ge0 _)) -hThis.
apply: le_trans (@hTerm _ _ b (hF i l)) _.
have hSum l0 : 0 <= \sum_(b0 < k) F i l0 b0.
  by apply: sumr_ge0=> b0 _; exact: hF i l0 b0.
apply: le_trans (@hTerm [the finType of 'I_n.+1] (fun l0 => \sum_(b0 < k) F i l0 b0) l hSum) _.
apply: (@hTerm _ _ i)=> i0.
by apply: sumr_ge0=> l0 _; apply: sumr_ge0=> b0 _; exact: hF i0 l0 b0.
Qed.

Theorem giusti_10_3_normal_second_square_estimate (c M L a b t : R) :
  0 <= M -> 0 <= L ->
  measure_almost_everywhere mu
    [set x | (normA (A x) <= M%:E)%E /\ is_strong_ellipticity_bound (A x) c /\
      (forall i j l z, `|DA j (i,l,z) x| <= L) /\
      (forall j, (\sum_(i < n.+1) \sum_(l < n.+1) \sum_(z < k)
        elliptic_coefficient (A x) i j l z * W i l x z) = corrected x j)] ->
  is_measure_measurable_function mu (partial_function_total (fun x => (W ord0 ord0 x : YN))) ->
  is_measure_measurable_function mu (real_total_integrand (fun x => (NY (rhs x))^+2)) ->
  Int (fun x => (NY (load x))^+2) a -> Int (fun x => (NH (G x))^+2) b -> Int Q t ->
  exists s, Int (fun x => (NY (W ord0 ord0 x))^+2) s /\
    0 <= s <= (c^-1)^+2*(3*(k%:R)^+2*(a+(d_count*L)^+2*b+(w_count*M)^+2*t)).
Proof.
move=> hM hL hA hNormal hRhs hF hG hT.
have hDom : measure_almost_everywhere mu [set x |
    NY (rhs x) <= k%:R*(NY (load x)+(d_count*L)*NH (G x)+(w_count*M)*Num.sqrt (Q x))].
  apply: (@measure_almost_everywhere_mono R S mu hm _ _ _ hA)=> x [hMA [_ [hDA _]]].
  change (is_true (NY (rhs x) <= k%:R*(NY (load x)+(d_count*L)*NH (G x)+(w_count*M)*Num.sqrt (Q x)))).
  rewrite -[d_count*L*NH (G x)]mulrA -[w_count*M*Num.sqrt (Q x)]mulrA.
  apply: (@giusti_10_3_normal_load_bound R S n k A W load G DA M L (NY (load x))
    (NH (G x)) (Num.sqrt (Q x)) x hM hL (inner_norm_nonnegative _ _)
    (inner_norm_nonnegative _ _) (@sqrtr_ge0 R _) hMA).
  - move=> j; have h := @euclidean_coordinate_bound R k (load x) j.
    by rewrite coordinate_basis_inner_norm mulr1 in h.
  - exact: hDA.
  - move=> l j; exact: (@hom_entry_le_norm R n.+1 k (G x) l j).
  exact: giusti_10_3_tangential_second_entry_bound.
have eQ : (fun x => (Num.sqrt (Q x))^+2) = Q.
  by apply: funext=> x; rewrite sqr_sqrtr ?giusti_10_3_tangential_second_square_nonnegative.
have [q [hq /andP[_ hqBound]]] := @giusti_10_3_normal_load_square_moment R S k mu hm rhs
  (fun x => NY (load x)) (fun x => NH (G x)) (fun x => Num.sqrt (Q x))
  (d_count*L) (w_count*M) a b t hRhs hDom hF hG (eq_ind_r (fun f => Int f t) hT eQ).
have hEq : measure_almost_everywhere mu [set x | (normA (A x) <= M%:E)%E /\
    is_strong_ellipticity_bound (A x) c /\ forall j,
      (\sum_(i < n.+1) \sum_(l < n.+1) \sum_(z < k)
        elliptic_coefficient (A x) i j l z * W i l x z) = corrected x j].
  by apply: (@measure_almost_everywhere_mono R S mu hm _ _ _ hA)=> x [hMA [hc [_ hEq]]].
have [s [hs /andP[hs0 hsB]]] := @giusti_10_3_normal_estimate_of_coordinate_equation R S n k
  mu hm A W corrected c M q hEq hNormal hq.
exists s; split=> //; apply/andP; split=> //.
exact: le_trans hsB (ler_wpM2l (sqr_ge0 _) hqBound).
Qed.
End BoundaryNormalSecondEstimate.
