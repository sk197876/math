(** Federer (1969), 4.1.25, p.383,
    supporting the injective coordinate image
    in 4.1.31: if one original
    fibre term remains and every other
    defined term is zero, the actual
    full-fibre vector sum equals that term. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing PairingLinear
  CurrentMultivectorDual MultivectorDualSealed ContinuousDualUP
  PartialFunctionUP PartialFunctionExtensionUP PartialFunctionExtensionSealed
  NumericalSumSingleSupport CurrentAreaFibreSumUP CurrentAreaFibreSumEvaluations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_area_fibre_single_point]: the
    original fibre and partial domain are
    unchanged. A total representative is used
    only at points whose original values
    are forced by the sum's own domain law.
    See Federer 4.1.25, p. 383. *)
Theorem current_area_fibre_single_point (R : realType) (h2 : (1+1:R)!=0)
    (X : choiceType) n m (f : X->R_n R n)
    (u : partial_function X (exterior_power (R_n R n) m))
    y eta a v :
  @is_current_area_fibre_sum R X n m f u y eta -> f a=y ->
  partial_function_graph u a v ->
  (forall x w,f x=y -> x!=a -> partial_function_graph u x w -> w=0) -> eta=v.
Proof.
move=> hSum hImage hPoint hRest.
pose w := @PartialFunctionExtension.value X (exterior_power (R_n R n) m) u 0%R.
have hW := @PartialFunctionExtension.laws X (exterior_power (R_n R n) m) u 0%R.
have hPointW : w a=v := hW a v hPoint.
have hRestW x : f x=y -> x!=a -> w x=0.
  move=> hx hxa.
  have [z hz] := @current_area_fibre_sum_input_domain R X n m f u y eta hSum x hx.
  by rewrite /w (hW x z hz) (@hRest x z hx hxa hz).
apply: (continuous_dual_injective (@current_multivector_continuous_dual R h2 n m)).
apply: hom_ext=> theta; rewrite !MultivectorDual.laws.
have hValue := current_area_fibre_sum_extension_evaluations hW hSum theta.
have hSingle := @numerical_sum_single_support R X [set x | f x=y]
  (fun x => (pairing (w x) theta)%:E) a hImage.
have hZero : forall x,f x=y -> x!=a -> (pairing (w x) theta)%:E=0.
  move=> x hx hxa; rewrite (@hRestW x hx hxa).
  change ((pairing_left theta 0)%:E=0); by rewrite linear0.
have hBoth := eq_trans (esym hValue) (hSingle hZero).
rewrite hPointW in hBoth.
injection hBoth=> hPair; exact: hPair.
Qed.
