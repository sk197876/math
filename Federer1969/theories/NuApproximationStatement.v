(** Federer (1969), 4.2.26, p. 432, (4.2.20)^nu.
    Approximation by a modular polyhedral chain after a
    diffeomorphism close to the identity. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormDiffeomorphismUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct LipschitzUP
  CurrentSpaces CurrentBoundary FlatCurrentsUP IntegralCurrentClassesUP
  EuclideanClosedSupportTube CurrentFlatLipschitzPushforwardSealed
  FlatChainsModNuCongruence FlatChainsModNuPolyhedral FlatChainsModNuNormalMass
  NuDeformationStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuApproximationStatement.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation bd j := (@current_boundary R h2 n j Full hFull).
Local Notation Cong m := (@nu_congruent R h2 n Full hFull nu m).
Local Notation IF m := (@is_integral_flat_current R h2 n Full hFull m).
Local Notation Flat m := (@is_flat_current R h2 n m Full hFull).
Local Notation NormMass m := (@nu_normal_mass R h2 n Full hFull nu m).
Local Notation InClass m := (@nu_deformation_in_class R h2 n nu m).
Local Notation PolyMod m :=
  (InClass m (@nu_polyhedral_classes R h2 n Full hFull nu m)).
Local Notation IntMod m := (InClass m (@nu_integral_classes R h2 n Full hFull
  nu m)).
Local Notation sptNu m := (@nu_support R h2 n Full hFull nu m).
Local Notation tube := (@euclidean_closed_support_tube R n).
Local Notation Push m f hLocal T hT := (@CurrentFlatLipschitzPushforward.value
  R h2 n n m Full Full hFull hFull f (fun _ _ => I) hLocal T hT).

(** Source for [nu_approximation_near_identity]: the geometry
    of the diffeomorphism in Federer 4.2.20, p. 417, with
    modular support in (4.2.20)^nu on p. 432. *)
Record nu_approximation_near_identity (A : set X) (e : R)
    (f g : X -> X) : Prop := {
  (** Source: the C^1 diffeomorphism, 4.2.20. *)
  nu_approximation_diffeomorphism : is_norm_diffeomorphism hNX hNX Full Full
  f g 1;
  (** Source: the Lipschitz bound for f, 4.2.20. *)
  nu_approximation_forward_bound : forall x y, NX (f x - f y) <= (1 + e) * NX
  (x - y);
  (** Source: the Lipschitz bound for the inverse, 4.2.20. *)
  nu_approximation_inverse_bound : forall x y, NX (g x - g y) <= (1 + e) * NX
  (x - y);
  (** Source: the displacement bound, 4.2.20. *)
  nu_approximation_displacement : forall x, NX (f x - x) <= e;
  (** Source: identity far from the original support, 4.2.20 and p. 432. *)
  nu_approximation_fixed_outside : forall x,
    (forall a, A a -> e <= NX (x - a)) -> f x = x
}.

(** Source for [nu_approximation_conclusions]: the conclusions
    of (4.2.20)^nu, Federer 4.2.26, p. 432, on actual
    representatives of the original quotient classes. *)
Record nu_approximation_conclusions m (e : R) (T P : C m)
    (f g : X -> X) : Prop := {
  (** Source: modular polyhedral class, (4.2.20)^nu. *)
  nu_approximation_polyhedral : PolyMod m P;
  (** Source: modular support of the polyhedral class, (4.2.20)^nu. *)
  nu_approximation_support : sptNu m P `<=` tube (sptNu m T) e;
  (** Source: geometry of the diffeomorphism, 4.2.20 and p. 432. *)
  nu_approximation_geometry : nu_approximation_near_identity (sptNu m T) e f g;
  (** Source: the modular normal-mass error, (4.2.20)^nu. *)
  nu_approximation_error : forall
    (hLocal : @is_locally_metric_lipschitz R XT XT Full f) (hT : Flat m T),
    (NormMass m (P - Push m f hLocal T hT) <= e%:E)%E
}.

(** Source for [nu_approximation_theorem_statement]: Federer
    (4.2.20)^nu on p. 432, including degree zero. *)
Definition nu_approximation_theorem_statement m : Prop :=
  (0 < nu)%N -> forall (T : C m) (e : R), IntMod m T -> 0 < e ->
  exists (P : C m) (f g : X -> X), nu_approximation_conclusions e T P f g.
End NuApproximationStatement.
