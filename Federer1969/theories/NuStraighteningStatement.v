(** Federer (1969), 4.2.19, pp. 415–417 for
    (4.2.20)^nu, p. 432. The intermediate modular
    straightening has a small integral homotopy correction. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentBoundary FlatCurrentsUP
  IntegralCurrentClassesUP LipschitzUP EuclideanClosedSupportTube
  FlatChainsModNuCongruence FlatChainsModNuNormalMass FlatChainsModNuPolyhedral
  CurrentFlatLipschitzPushforwardSealed NuDeformationStatement
  NuApproximationStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuStraighteningStatement.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation bd j := (@current_boundary R h2 n j Full hFull).
Local Notation Cong m := (@nu_congruent R h2 n Full hFull nu m).
Local Notation F m := (@is_flat_current R h2 n m Full hFull).
Local Notation Nnu m := (@nu_normal_mass R h2 n Full hFull nu m).
Local Notation InClass m := (@nu_deformation_in_class R h2 n nu m).
Local Notation PolyMod m :=
  (InClass m (@nu_polyhedral_classes R h2 n Full hFull nu m)).
Local Notation IntMod m :=
  (InClass m (@nu_integral_classes R h2 n Full hFull nu m)).
Local Notation sup m := (@nu_support R h2 n Full hFull nu m).
Local Notation tube := (@euclidean_closed_support_tube R n).
Local Notation Push m f hf T hT := (@CurrentFlatLipschitzPushforward.value
  R h2 n n m Full Full hFull hFull f (fun _ _ => I) hf T hT).

(** Source for [nu_straightening_conclusions]: the conclusions
    of the intermediate straightening in the proof of 4.2.20,
    p. 417, with modular mass, support and classes on p. 432. *)
Record nu_straightening_conclusions m (d : R) (T P : C m) (S : C m.+1)
    (f g : X -> X) : Prop := {
  (** Source: the polyhedral term in 4.2.19, p. 417. *)
  nu_straightening_polyhedral : PolyMod m P;
  (** Source: the integral correction in 4.2.19, p. 417. *)
  nu_straightening_integral : IntMod m.+1 S;
  (** Source: g_# T − boundary S is the polyhedral class. *)
  nu_straightening_decomposition : forall
    (hf : @is_locally_metric_lipschitz R XT XT Full f) (hT : F m T),
    Cong m (Push m f hf T hT) (P + bd m S);
  (** Source: the normal-mass estimate of 4.2.19, p. 417. *)
  nu_straightening_error : (Nnu m.+1 S < d%:E)%E;
  (** Source: support in the permitted tube, 4.2.19 and 4.2.20. *)
  nu_straightening_support : sup m P `|` sup m.+1 S `<=` tube (sup m T) d;
  (** Source: the geometry of the supported diffeomorphism, 4.2.19. *)
  nu_straightening_geometry : @nu_approximation_near_identity R n (sup m T) d
  f g
}.
(** Source for [nu_straightening_positive_statement]: the
    positive-degree variant of 4.2.19, used twice in
    Federer (4.2.20)^nu, p. 432. *)
Definition nu_straightening_positive_statement : Prop :=
  forall j (T : C j.+1) d, IntMod j.+1 T -> PolyMod j (bd j T) -> 0 < d ->
  exists (P : C j.+1) (S : C j.+2) (f g : X -> X),
    nu_straightening_conclusions d T P S f g.
End NuStraighteningStatement.
