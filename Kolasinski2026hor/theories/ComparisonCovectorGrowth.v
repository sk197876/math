(** MK2, Lemma 6.14, p. 20. A uniform bound on the Hessian
    gives the growth and measurability needed for the nonlinear action. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanHomInnerCharts EuclideanRankOneInner FiniteCoordinates
  InnerNorm InnerMetric InnerProductUP FiniteCoordinates GradientKernelConvolution EllipticCoordinateEnergy
  RealMetricBackground BorelFunctionUP NormMetricScaleContinuity.
From Federer Require Import BorelFunctionBasic.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonCovectorGrowth.
Variables (R : realType) (m k : nat).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hH).
Local Notation W := (inner_metric_space hH).
Local Notation T := (real_line_metric R).
Local Notation J := [the finType of ('I_m * 'I_k)%type].
Local Notation e j := (euclidean_rank_one_hom (@coordinate_basis R m j.1) (@coordinate_basis R k j.2)).
Local Notation coeff z j := (z (@coordinate_basis R m j.1) j.2).

Theorem mk2_6_14_covector_growth_of_difference_bound (dF : H -> Hom H R^o) K :
  0 <= K ->
  (forall z z' t, `|dF z t-dF z' t| <= K*N (z-z')*N t) ->
  (exists M, 0 <= M /\ forall z t, `|dF z t| <= M*(1+N z)*N t) /\
  forall t, is_borel_function (fun z : W => (dF z t : T)).
Proof.
move=> hK hDiff.
pose B := \sum_(j : J) `|dF 0 (e j)|.
have hB : 0 <= B by rewrite /B; apply: sumr_ge0=> j _; exact: normr_ge0.
have hAtZero t : `|dF 0 t| <= B*N t.
  have e0 : dF 0 t = \sum_(j : J) coeff t j*dF 0 (e j).
    change (hom_as_linear (dF 0) t = \sum_(j : J) coeff t j*dF 0 (e j)).
    rewrite {1}(@elliptic_coordinate_hom_expansion R m k t) linear_sum.
    by apply: eq_bigr=> j _; rewrite linearZ hom_as_linearE.
  rewrite e0.
  apply: le_trans (ler_norm_sum _ _ _) _.
  rewrite /B big_distrl; apply: ler_sum=> [[i j]] _.
  change (`|coeff t (i,j)*dF 0 (e (i,j))| <= `|dF 0 (e (i,j))|*N t).
  have e1 : `|dF 0 (e (i,j))|*N t = N t*`|dF 0 (e (i,j))| := mulrC _ _.
  rewrite normrM e1.
  exact: (@ler_wpM2r R _ (normr_ge0 _) _ _ (@hom_entry_le_norm R m k t i j)).
split.
- exists (K+B); split; first exact: addr_ge0 hK hB.
  move=> z t.
  have h := ler_normD (dF z t-dF 0 t) (dF 0 t).
  rewrite subrK in h.
  apply: le_trans h _.
  have hZ := hDiff z 0 t; rewrite subr0 in hZ.
  apply: le_trans (lerD hZ (hAtZero t)) _.
  rewrite -mulrDl; apply: (@ler_wpM2r R _ (inner_norm_nonnegative hH t)).
  have e0 : (K+B)*(1+N z)=K*N z+B+(K+B*N z) by ring.
  by rewrite e0 lerDl addr_ge0 ?mulr_ge0 ?inner_norm_nonnegative.
move=> t; apply: continuous_borel_function.
have ht : 0 <= K*N t := mulr_ge0 hK (inner_norm_nonnegative hH _).
apply: (@metric_fixed_lipschitz_continuous R W T _ _ ht)=> z z'.
change (`|dF z t-dF z' t| <= K*N t*N (z-z')).
by rewrite mulrAC; exact: hDiff.
Qed.
End ComparisonCovectorGrowth.
