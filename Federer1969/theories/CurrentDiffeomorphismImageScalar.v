(** Federer (1969), 4.1.31, p.391:
    the actual C1 diffeomorphism image
    is homogeneous on original locally
    flat currents. Use the preceding
    local image linearity and equality
    laws of 4.1.14. All properness
    evidence follows from the original
    inverse diffeomorphism, and the caller's
    actual local-flatness evidence is retained. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormRegularity NormDiffeomorphismUP
  NormLocalLipschitzScalarProduct InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces
  FlatCurrentsUP FlatCurrentUnion FlatCurrentScalarClosure
  CurrentLipschitzPushforwardSealed CurrentLipschitzPushforwardBasic
  CurrentFlatPushforwardZero SubmanifoldDiffeomorphismCurrentProper.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DiffeomorphismImageScalar.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Variables U V:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Hypothesis hV:forall y,V y->norm_domain_interior NX V y.
Variables f g:X->X.
Hypothesis hD:is_norm_diffeomorphism hNX hNX U V f g 1%N.
Let hImage:=@norm_diffeomorphism_maps R X X NX NX hNX hNX U V f g 1%N hD.
Let hLocal:=@norm_class_one_locally_metric_lipschitz R X X NX NX hNX hNX U f
  ((@norm_class_firstP R X X NX NX hNX hNX U f).1
    (norm_diffeomorphism_forward_class hD)).
Local Notation C:=(@current_space R h2 n U hU m).
Local Notation LocalFlat:=(@is_locally_flat_current R h2 n m U hU).
Local Notation Proper:=(fun T:C=>@submanifold_diffeomorphism_current_proper
  R h2 n m U V hU f g hD T).
Local Notation Push:=(@CurrentLipschitzPushforward.value R h2 n n m
  U V hU hV f hImage hLocal).

(** Source for [current_diffeomorphism_zero_locally_flat]: Federer 4.1.31, p. 391.
    The zero current is locally flat. This supplies the zero case in the scalar image law. *)
Local Lemma current_diffeomorphism_zero_locally_flat:LocalFlat (0:C).
Proof.
move=>gamma.
exact:(@flat_current_scalar_multiplier R h2 n m U hU gamma 0
  (@flat_current_zero R h2 n m U hU)).
Qed.

(** Source for [current_diffeomorphism_image_zero]:
    the original actual locally flat
    image sends zero to zero,
    supporting 4.1.31, p.391.
    Any original local-flatness proof may
    be supplied. The original compact
    flat agreement and zero-image laws
    prove the equality without a new
    linear or proper image construction. *)
Theorem current_diffeomorphism_image_zero (hZero:LocalFlat (0:C)):
  Push 0 hZero (Proper 0)=0.
Proof.
pose hFlatZero:=@flat_current_zero R h2 n m U hU.
have hCompact:=@current_lipschitz_pushforward_compact R h2 n n m
  U V hU hV f hImage hLocal 0 hZero (Proper 0) hFlatZero.
have hZeroImage:=@current_flat_lipschitz_pushforward_zero R h2 n n m
  U V hU hV f hImage hLocal hFlatZero.
exact:eq_trans hCompact hZeroImage.
Qed.

(** Source for [current_diffeomorphism_image_scalar]:
    f#(cT)=c f#T for the
    original actual locally flat current
    image, as used in the
    Gauss–Green proof, 4.1.31, p.391.
    The current degree and scalar
    may be zero. Local-flatness evidence
    for T and cT is
    arbitrary; properness is derived from
    the C1 diffeomorphism on the
    original open domains. No compact
    support, mass or normality premise
    is added. *)
Theorem current_diffeomorphism_image_scalar (c:R) (T:C)
    (hT:LocalFlat T) (hScaled:LocalFlat (c*:T)):
  Push (c*:T) hScaled (Proper (c*:T))=c*:Push T hT (Proper T).
Proof.
pose hZero:=current_diffeomorphism_zero_locally_flat.
pose hCombination:=@locally_flat_current_linear_combination R h2 n m U hU
  c T 0 hT hZero.
have hSource:c*:T+0=c*:T by rewrite addr0.
have hValue:=@current_lipschitz_pushforward_congruence R h2 n n m
  U V hU hV f hImage hLocal (c*:T+0) (c*:T)
  hCombination hScaled (Proper (c*:T+0)) (Proper (c*:T)) hSource.
have hLinear:=@current_lipschitz_pushforward_linear R h2 n n m
  U V hU hV f hImage hLocal c T 0 hT hZero
  (Proper T) (Proper 0) (Proper (c*:T+0)).
apply:(eq_trans (esym hValue));apply:(eq_trans hLinear).
by rewrite (current_diffeomorphism_image_zero hZero) addr0.
Qed.
End DiffeomorphismImageScalar.
