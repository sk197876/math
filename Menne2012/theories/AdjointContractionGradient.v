(** Menne (2012), Lemma 7.8, p. 42.
    The gradient of the contracted zero extension is its contracted
    weak gradient multiplied by the inverse contraction factor. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormRegularity
  NormClassOneUP NormDifferentialUP NormDifferentialSealed PartialFunctionExtensionSealed
  ContinuousRealFunctional EuclideanLebesgueDimensions MeasureUP
  MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP
  SummableRealArithmetic.
From Menne2012 Require Import AdjointContraction.
From Menne2012 Require Import AdjointAffineTests.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ContractionGradient.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NX := (inner_norm hX).
Local Notation NR := (fun z : R^o => (`|z|)%R).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).

Definition menne_adjoint_scalar_test (phi : X -> R^o) :=
  norm_class_all_orders GX GS setT phi /\
  exists K : set T, compact K /\ (forall x, ~K x -> phi x = 0).

Definition menne_adjoint_test_differential (phi : X -> R^o) :=
  @PartialFunctionExtension.value X (Hom X R^o)
    (@NormDifferential.value R X R^o NX NR GX GS setT phi) 0.

Lemma menne_adjoint_test_differential_unique phi x (D : Hom X R^o) :
  has_norm_differential NX NR setT phi x D ->
  menne_adjoint_test_differential phi x = D.
Proof.
move=> hD.
apply: (@PartialFunctionExtension.laws X (Hom X R^o)
  (@NormDifferential.value R X R^o NX NR GX GS setT phi) 0 x D).
exact: ((@NormDifferential.laws R X R^o NX NR GX GS setT phi x D).2 hD).
Qed.

Lemma menne_adjoint_test_differential_actual phi :
  menne_adjoint_scalar_test phi ->
  forall x, has_norm_differential NX NR setT phi x
    (menne_adjoint_test_differential phi x).
Proof.
move=> [hPhi _] x.
have [D hD] := (@norm_class_firstP R X R^o NX NR GX GS setT phi).1 (hPhi 1%N).
have hActual := @norm_class_one_differential R X R^o NX NR _ _ _ hD x I.
by rewrite (menne_adjoint_test_differential_unique hActual).
Qed.

(** The signed weak-gradient equation, tested in each source direction
    and evaluated against continuous linear functionals on the target. *)
Definition menne_adjoint_has_weak_gradient (u : X -> Y) (Du : X -> H) :=
  forall (phi : X -> R^o), menne_adjoint_scalar_test phi ->
  forall (v : X) (alpha : {linear Y -> R^o}),
    is_continuous_real_functional GY alpha ->
    exists d : R,
      Int (fun x => menne_adjoint_test_differential phi x v * alpha (u x)) d /\
      Int (fun x => phi x * alpha (Du x v)) (-d).

Theorem menne_7_8_contracted_weak_gradient (a : X) (s : R)
    (u : X -> Y) (Du : X -> H) :
  0 < s -> menne_adjoint_has_weak_gradient u Du ->
  menne_adjoint_has_weak_gradient
    (@menne_adjoint_contracted_field R m k a s u)
    (@menne_adjoint_contracted_gradient R m k a s Du).
Proof.
move=> hs hWeak phi hPhi v alpha hAlpha.
pose pull := @menne_adjoint_contraction_source R m a s.
pose push := @menne_adjoint_contraction_target R m a s.
pose b := a - s*:a.
pose psi x := phi (push x).
have hSP x : push (pull x) = x := @menne_adjoint_contraction_sourceK R m a s hs x.
have ePush x : push x = s*:x+b.
  by rewrite /push /menne_adjoint_contraction_target /b scalerBr addrCA.
have ePsi : psi = (fun x => phi (s*:x+b)).
  by apply: funext=> x; rewrite /psi ePush.
have hPsi : menne_adjoint_scalar_test psi.
  have [hSmooth [K [hCompact hOff]]] := hPhi.
  rewrite ePsi; split.
  - exact: (@menne_adjoint_affine_test_smooth R m phi s b hSmooth).
  exact: (@menne_adjoint_affine_test_support R m phi s b K (lt0r_neq0 hs) hCompact hOff).
have eD x : menne_adjoint_test_differential psi (pull x) v =
    s * menne_adjoint_test_differential phi x v.
  have hD := menne_adjoint_test_differential_actual hPhi x.
  have eX : s*:pull x+b = x by rewrite -ePush hSP.
  have hD' : has_norm_differential NX NR setT phi (s*:pull x+b)
      (menne_adjoint_test_differential phi x) by rewrite eX.
  have hDpsi := @menne_adjoint_affine_test_differential R m phi s b
    (pull x) _ hD'.
  rewrite ePsi (menne_adjoint_test_differential_unique hDpsi).
  exact: hom_scaleE.
have [e [he hge]] := hWeak psi hPsi v alpha hAlpha.
have hLeft := @menne_adjoint_contraction_integral R m a s _ _ hs he.
have hRight := @menne_adjoint_contraction_integral R m a s _ _ hs hge.
pose uC := @menne_adjoint_contracted_field R m k a s u.
pose dC := @menne_adjoint_contracted_gradient R m k a s Du.
exists (s^-1 * (s^+m*e)); split.
- have hI := @real_total_integral_scale R X Leb hLeb _ _ s^-1 hLeft.
  apply: (measure_integral_graph_equivalent _ hI)=> x z.
  rewrite !real_total_integrand_graph eD /uC /menne_adjoint_contracted_field.
  by rewrite !mulrA mulVf ?mul1r // lt0r_neq0.
- have hI := @real_total_integral_scale R X Leb hLeb _ _ s^-1 hRight.
  rewrite mulrN mulrN in hI.
  apply: (measure_integral_graph_equivalent _ hI)=> x z.
  rewrite !real_total_integrand_graph /psi hSP /dC
    /menne_adjoint_contracted_gradient hom_scaleE linearZ /=.
  by rewrite mulrCA.
Qed.
End ContractionGradient.
