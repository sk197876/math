(** Giusti (2003), Theorem 10.3. The quadratic-mean derivative
    representative on the finite cover satisfies the original
    weak derivative identity throughout the open domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP NormBoundedLinearTopology
  SymmetricMultiIndices EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureFiniteClosure
  MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality AdmissibleDeformationRectifiableRestriction
  TotalScalarLpUP SummableRealFunctionUP.
From GT2001 Require Import WeakDerivative SobolevLocalIntegrability.
From Giusti2003 Require Import BoundaryWeakDerivativeRestriction BoundaryWeakDerivativeCover BoundaryWeakDerivativeAgreement.
From Giusti2003 Require Import BoundaryOverlapAgreement BoundaryLocalWeakDerivativeUnique BoundaryCoverSquareRepresentative.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryFiniteCoverWeakDerivative.
Variables (R : realType) (m : nat) (J : finType).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation T := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set T.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set E)).
Variables (P C : J -> set T).
Hypotheses (hPo : forall i, open (P i))
  (hPu : forall i, P i `<=` U)
  (hPm : forall i, measure_measurable Leb (P i : set E))
  (hCP : forall i, C i `<=` P i)
  (hCM : forall i, measure_measurable Leb (C i : set E))
  (hDisj : forall i j, i != j -> forall x, C i x -> ~ C j x)
  (hCover : U `<=` \bigcup_i C i).
Local Notation mu W := (measure_restrict Leb (W : set E)).
Local Notation hm W := (measure_restrict_is_measure hLeb (W : set E)).
Local Notation LP W f := (total_scalar_lp (mu W) (2:R)%:E f).
Local Notation I W g a := (is_measure_integral (mu W) (real_total_integrand g) a%:E).
Local Notation AH f g W := (measure_almost_everywhere (mu W) [set x : E | f x=g x]).

Definition giusti_10_3_cover_patch_interior i x (hx : P i x) : norm_domain_interior NX (P i) x :=
  (@norm_domain_interior_neighbourhood R X NX GX (P i) x).2 (open_nbhs_nbhs (conj (@hPo i) hx)).

Theorem giusti_10_3_finite_cover_weak_derivative d (alpha : symmetric_indices m d)
    (u : X -> R) (f : J -> X -> R) mass (a : J -> R) :
  0 <= mass -> (mu U) setT=mass%:E -> @locally_integrable R m U u ->
  (forall i, LP (P i) (f i) /\ I (P i) (fun x => (f i x)^+2) (a i)) ->
  (forall i, @has_weak_derivative R m (P i) (@giusti_10_3_cover_patch_interior i) d alpha u (f i)) ->
  exists w : X -> R, LP U w /\ @has_weak_derivative R m U hU d alpha u w /\
    exists b, I U (fun x => (w x)^+2) b /\ 0 <= b <= \sum_i a i.
Proof.
move=> hm0 hmE hu hL hWeak.
have hCU i : C i `<=` U := subset_trans (@hCP i) (@hPu i).
have [w [hW [hWcell hB]]] := @giusti_10_3_square_representative_from_cover R E J Leb hLeb U C P
  hCU hCP hCM hDisj hCover f a hL.
have hAgree i j : AH (f i) (f j) (P i `&` P j).
  pose S := P i `&` P j.
  have hSO : open S := openI (@hPo i) (@hPo j).
  have hSM := @measure_measurable_intersection R E Leb hLeb (P i) (P j) (hPm i) (hPm j).
  pose hS x (hx : S x) := (@norm_domain_interior_neighbourhood R X NX GX S x).2
    (open_nbhs_nbhs (conj hSO hx)).
  apply: (@giusti_10_3_local_weak_derivative_unique R m S hS hSM d alpha u (f i) (f j)).
  - exact: (@giusti_10_3_weak_derivative_restrict R m S (P i) hS (@giusti_10_3_cover_patch_interior i)
      (fun _ hx => hx.1) d alpha u (f i) (hWeak i)).
  exact: (@giusti_10_3_weak_derivative_restrict R m S (P j) hS (@giusti_10_3_cover_patch_interior j)
    (fun _ hx => hx.2) d alpha u (f j) (hWeak j)).
have hLocal i :
    @has_weak_derivative R m (P i) (@giusti_10_3_cover_patch_interior i) d alpha u w.
  have hPt j : measure_almost_everywhere (mu (P i))
      [set x : E | P j x -> f j x=f i x].
    exact: (@giusti_10_3_overlap_almost_implication R E Leb (P j) (P i)
      [set x : E | f j x=f i x] (hAgree j i)).
  have hAll := @measure_almost_everywhere_countable R E J (mu (P i)) (hm (P i)) setT
    (fun j => [set x : E | P j x -> f j x=f i x]) (countableP _) (fun j _ => hPt j).
  have hIn := @measure_restrict_almost_everywhere_set R E Leb hLeb (P i).
  have hBoth := @measure_almost_everywhere_and R E (mu (P i)) (hm (P i)) _ _ hIn hAll.
  have hEq : AH (f i) w (P i).
    apply: (@measure_almost_everywhere_mono R E (mu (P i)) (hm (P i)) _ _ _ hBoth)=> x [hx hId].
    have [j _ hj] := @hCover x (@hPu i x hx).
    have h := hId j Logic.I (@hCP j x hj).
    change (f i x = w x).
    by rewrite (@hWcell j x hj) h.
  apply: (@giusti_10_3_weak_derivative_almost_agreement R m (P i)
    (@giusti_10_3_cover_patch_interior i) (hPm i) d alpha u u (f i) w (hWeak i) _ hEq).
  apply: (@measure_almost_everywhere_mono R E (mu (P i)) (hm (P i)) _ _ _ hIn).
  by move=> x _.
pose Phi := P @` setT.
have hPhi (S : set T) : Phi S -> open S.
  by move=> [i _ <-]; exact: hPo.
have hEqU : (\bigcup_(S in Phi) S) = U.
  apply/seteqP; split=> x.
  - by move=> [S [i _ <-] hx]; exact: (@hPu i x hx).
  move=> hx; have [i _ hi] := @hCover x hx.
  by exists (P i); [exists i | exact: (@hCP i x hi)].
have hp : (1:R) < 2 by rewrite ltr1n.
have hw := @gt_7_22_lp_locally_integrable R m U 2 mass w hp hm0 hmE hW.
exists w; split=> //; split; last exact: hB.
apply: (@giusti_10_3_weak_derivative_from_cover R m U Phi hU hPhi hEqU d alpha u w hu hw).
move=> S hS.
have [i _ hi] := hS.
subst S.
have e : @giusti_10_3_patch_interior R m Phi hPhi (P i) hS =
    @giusti_10_3_cover_patch_interior i by apply: Prop_irrelevance.
by rewrite e; exact: hLocal.
Qed.
End BoundaryFiniteCoverWeakDerivative.
