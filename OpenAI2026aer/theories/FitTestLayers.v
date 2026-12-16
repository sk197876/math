(** OpenAI (2026), Lemma 7.1. The directional derivatives of a scalar test function *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP RealNormUP Hom Bilinear NormRegularity NormDifferentialUP
  NormClassOneUP NormDifferentialLocal NormDifferentialChain NormDifferentialLinear
  NormDifferentialDirectional NormDifferentialFiniteCalculus ProductInnerDifferential NormHigherDifferentialUP
  NormHigherDifferentialFields NormHigherDifferentialUnique NormCompactFunctionBound
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearZero
  ContinuousMultilinearNorm ContinuousMultilinearEvaluationBound
  ConcatenatedFamilies MultilinearArguments MultilinearSuccessorArguments
  NormMetric.
From Federer Require Import NormClassHigherFields NormRegularityOperations NormRegularityLocal
  NormHigherDifferentialLocal NormHigherDifferentialArithmetic NormHigherDifferentialConstant
  NormHigherDifferentialFiniteSums.

From Federer Require Import NormOperatorNormUP.
From OpenAI2026aer Require Import OperatorCalculus GluedJet GluedJetEvaluation FitLayer FitLayerTaylor FitLayerSupport.
From Federer Require Import EuclideanInnerProduct InnerNorm EuclideanCoordinateMetric
  FiniteCoordinates GrassmannAbbreviations HilbertFormCompactness.
From Federer Require Import InnerConvex InnerNormDifferential NormConvexHullDiameter
  NormDifferentialSubtraction NormDifferentialConvexBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitTestLayers.
Variables (R : realType) (m : nat).
Local Notation E := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation NO := (inner_norm ip).
Local Notation gn := (inner_norm_real_norm ip).
Local Notation basis := (@coordinate_basis R m).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation ga := (scalar_absolute_value_norm R).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j E R^o NO abs gn ga).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j E R^o NO abs gn ga).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j E R^o NO abs gn ga).
Local Notation law := (fun j => @ContinuousMultilinear.laws R j E R^o NO abs gn ga).
Local Notation HD := (@has_norm_higher_differential R E R^o NO Z ev ZN).
Local Notation jet := (@aer_glued_jet R E R^o NO abs gn ga).
Local Notation tuple := (@aer_fit_pure_tuple R E).
Local Notation empty := [ffun _ : 'I_0 => (0:E)].


(** Source for [aer_fit_test_distance]: blueprint eq:ce:inverse.
    The first derivative bound in the test norm gives
    a global Lipschitz bound. *)
Lemma aer_fit_test_distance f d A :
  0 <= A -> jet setT f d.+1 1 A ->
  forall x y, `|f x-f y| <= A*NO (x-y).
Proof.
move=> ap reg x y.
have [F [df _]] := @norm_class_higher_fields R E R^o NO abs gn ga
  Z ev ZN law setT f d.+1 reg.1.
have le := @aer_fit_layer_distance R E R^o NO abs gn ga f d.+1 A F
  ap reg (fun j jk z => df j jk z I) 0%N empty x y (ltn0Sn _).
by rewrite (df _ (leq0n _) x I).2 (df _ (leq0n _) y I).2 big_ord0 mulr1 in le.
Qed.

(** Source for [aer_fit_test_layers]: blueprint eq:ce:inverse.
    The derivatives in one direction satisfy the same support
    and Lipschitz bounds as the test. The next derivative
    gives the Taylor remainder along the coordinate line. *)
Theorem aer_fit_test_layers f d A s :
  0 <= A -> jet setT f d.+1 1 A -> (forall x, s < NO x -> f x = 0) ->
  exists u : 'I_m -> nat -> E -> R,
  [ /\ forall i, u i 0%N = f,
    forall i r, (r <= d)%N -> forall x, `|u i r x| <= A,
    forall i r, (r <= d)%N -> forall x y, `|u i r x-u i r y| <= A*NO (x-y),
    forall i r, (r <= d)%N -> forall x, s < NO x -> u i r x = 0 &
    forall i r, (r < d)%N -> forall x h, 0 <= h ->
      `|u i r (x+h *: basis i)-u i r x-h*u i r.+1 x| <= A*h^+2 ].
Proof.
move=> ap reg off.
have [F [raw _]] := @norm_class_higher_fields R E R^o NO abs gn ga
  Z ev ZN law setT f d.+1 reg.1.
have df j (jk : (j <= d.+1)%N) z : HD setT f j z (F j z) := raw _ jk z I.
pose u i j (x : E) := ev j (tuple (basis i) j) (F j x).
have unit i := @euclidean_coordinate_unit_norm R m i.
have one i j := @aer_fit_pure_product R E NO (basis i) j (unit i).
pose B := [set x : E | s < NO x].
have inside x (bx : B x) : norm_domain_interior NO B x.
  exists (NO x-s); split; first by rewrite subr_gt0.
  move=> h small; rewrite /B /=.
  have le := inner_norm_reverse_triangle ip (x+h) x.
  rewrite addrAC subrr add0r ler_norml in le.
  have [left _] := andP le; by lra.
exists u; split.
- move=> i; apply: funext=> x; exact (df _ (leq0n _) x).2.
- move=> i r rd x.
  exact (@aer_fit_pure_bound R E R^o NO abs gn ga f d.+1 A F reg df
    (basis i) r x (unit i) (leqW rd)).
- move=> i r rd x y.
  have le := @aer_fit_layer_distance R E R^o NO abs gn ga f d.+1 A F ap reg df
    r (tuple (basis i) r) x y rd.
  by rewrite one mulr1 in le.
- move=> i r rd x sx.
  exact (@aer_fit_pure_support R E R^o NO abs gn ga f d.+1 F df
    (basis i) B inside off r (leqW rd) x sx).
move=> i r rd x h hp.
have le := @aer_fit_layer_coordinate R E R^o NO abs gn ga f d.+1 A F
  ap reg df r (tuple (basis i) r) (basis i) x h rd (unit i) hp.
by rewrite one mulr1 in le.
Qed.
End FitTestLayers.
