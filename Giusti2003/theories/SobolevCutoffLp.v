(** Giusti (2003), section 3.4, Theorem 3.10. Multiplication by
    the cutoff and its bounded first derivatives preserves the
    strong Lp approximation of the value and derivative fields. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerNormInequalities EuclideanCoordinateMetric
  RealNormUP NormMetric FiniteCoordinates MeasureUP MeasurableFunctionUP TotalScalarArithmetic
  TotalScalarLpUP TotalScalarLpLattice TotalScalarLpClosure TotalScalarLpFiniteSeminorm
  FunctionLatticeSeminormUP LinfinitySequenceEnvelope.
From GT2001 Require Import SobolevGradientLength.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevCutoffLp.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable p : R.
Local Notation M f := (is_measure_measurable_function mu (total_scalar_function f)).
Local Notation L f := (total_scalar_lp mu p%:E f).
Local Notation N f := (finite_total_scalar_lp_norm mu p%:E f).
Local Notation hN := (@finite_total_scalar_lp_norm_laws R X mu hm p%:E).

Lemma giusti_3_10_bounded_multiplier (a f : X -> R) b :
  0 <= b -> M a -> (forall x, `|a x| <= b) -> L f ->
  L (fun x => a x*f x) /\ N (fun x => a x*f x) <= b*N f.
Proof.
move=> hb ha hB hf.
have hDom x : `|a x*f x| <= `|b*f x|.
  by rewrite !normrM (ger0_norm hb); exact: (@ler_wpM2r R _ (normr_ge0 _) _ _ (hB x)).
have hA := @total_scalar_lp_scale R X mu hm p%:E b f hf.
have hM := @measurable_total_scalar_product R X mu hm a f ha hf.2.1.
have hF := @total_scalar_lp_domination R X mu hm p%:E _ _ hA hM hDom.
split=> //.
have h := @finite_total_scalar_lp_norm_order R X mu hm p%:E _ _ hF hA hDom.
by rewrite (function_seminorm_scale hN b hf) (ger0_norm hb) in h.
Qed.

Variable m : nat.
Local Notation V := (R_n R m).
Local Notation NV := (inner_norm (@euclidean_inner_productP R m)).
Variables (eta : X -> R) (J : X -> V) (b : R).
Hypotheses (hEta : M eta) (hEtaB : forall x, `|eta x| <= 1)
  (hJ : forall i, M (fun x => J x i)) (hb : 0 <= b) (hJB : forall x, NV (J x) <= b).

Lemma giusti_3_10_cutoff_gradient_lp (f : X -> R) (F : X -> V) :
  1 <= p -> L f -> (forall i, L (fun x => F x i)) -> L (fun x => NV (F x)) ->
  L (fun x => NV (eta x*:F x+f x*:J x)) /\
  N (fun x => NV (eta x*:F x+f x*:J x)) <= N (fun x => NV (F x))+b*N f.
Proof.
move=> hp hf hF hG.
have hProd i : L (fun x => (eta x*:F x+f x*:J x) i).
  have h1 := (@giusti_3_10_bounded_multiplier eta (fun x => F x i) 1 ler01 hEta hEtaB (hF i)).1.
  have hBi x : `|J x i| <= b.
    apply: le_trans _ (hJB x).
    exact: (@euclidean_coordinate_norm_bound R m i (J x)).
  have h2 := (@giusti_3_10_bounded_multiplier (fun x => J x i) f b hb (hJ i) hBi hf).1.
  have h := @total_scalar_lp_add R X mu hm p%:E _ _ h1 h2.
  have e : (fun x => (eta x*:F x+f x*:J x) i) =
      fun x => eta x*F x i+J x i*f x.
    apply: funext=> x.
    rewrite !ffunE.
    change (eta x*F x i+f x*J x i=eta x*F x i+J x i*f x).
    by rewrite [f x*J x i]mulrC.
  by rewrite e.
have hLength := @gt_sobolev_gradient_length_lp R X m mu hm p hp _ hProd.
pose rhs x := NV (F x)+b*`|f x|.
have hAbs := @total_scalar_lp_absolute R X mu hm p%:E f hf.
have hB := @total_scalar_lp_scale R X mu hm p%:E b _ hAbs.
have hR : L rhs := @total_scalar_lp_add R X mu hm p%:E _ _ hG hB.
have hDom x : `|NV (eta x*:F x+f x*:J x)| <= `|rhs x|.
  have hh : 0 <= rhs x by rewrite /rhs addr_ge0 ?inner_norm_nonnegative ?mulr_ge0 ?normr_ge0.
  rewrite (ger0_norm hh) (ger0_norm (inner_norm_nonnegative _ _)).
  apply: le_trans (inner_norm_triangle _ _ _) _.
  rewrite /rhs !inner_normZ.
  apply: lerD.
  - by rewrite -{2}[NV (F x)]mul1r; exact: (@ler_wpM2r R _ (inner_norm_nonnegative _ _) _ _ (hEtaB x)).
  by rewrite [b*_]mulrC; exact: (@ler_wpM2l R _ (normr_ge0 _) _ _ (hJB x)).
split=> //.
apply: le_trans (@finite_total_scalar_lp_norm_order R X mu hm p%:E _ _ hLength hR hDom) _.
have eAbs : N (fun x => `|f x|) = N f.
  have eAbsNorm x : `|(`|f x|)| = `|f x| := ger0_norm (normr_ge0 _).
  apply/eqP; rewrite eq_le; apply/andP; split.
  - by apply: (@finite_total_scalar_lp_norm_order R X mu hm p%:E _ _ hAbs hf)=> x; rewrite eAbsNorm.
  by apply: (@finite_total_scalar_lp_norm_order R X mu hm p%:E _ _ hf hAbs)=> x; rewrite eAbsNorm.
have h := function_seminorm_triangle hN hG hB.
by rewrite (function_seminorm_scale hN b hAbs) (ger0_norm hb) eAbs in h.
Qed.
End SobolevCutoffLp.
