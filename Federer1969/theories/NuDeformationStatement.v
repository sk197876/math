(** Federer (1969), 4.2.26, p. 431. The deformation theorem for
    flat chains modulo positive nu, with the estimates of 4.2.9
    stated on the original currents representing the classes. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces
  CurrentBoundary IntegralCurrentClassesUP IntegralCurrentGroupSpaces
  PolyhedralCurrentUnion FlatChainsModNuCongruence FlatChainsModNuPolyhedral
  FlatChainsModNuMass FlatChainsModNuNormalMass
  DeformationTheoremStatement EuclideanClosedSupportTube.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationStatement.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variable nu : nat.
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation Mnu d := (@nu_mass R h2 n Full hFull nu d).
Local Notation Nnu d := (@nu_normal_mass R h2 n Full hFull nu d).
Local Notation spt d := (@current_support R h2 n Full hFull d).
Local Notation sptNu d := (@nu_support R h2 n Full hFull nu d).
Local Notation bd d := (@current_boundary R h2 n d Full hFull).
Local Notation flatMod d := (@is_integral_flat_current R h2 n Full hFull d).
Local Notation cong d := (@nu_congruent R h2 n Full hFull nu d).
Local Notation tube := (@euclidean_closed_support_tube R n).
Local Notation grid e d := (@deformation_dilated_skeleton R n e d).
Local Notation gamma d := (@deformation_theorem_constant R n d).
Local Notation Group d := (@nu_flat_chain_group R h2 n Full hFull nu d).
Local Notation ordinary d :=
  (@global_integral_flat_current_inclusion R h2 n d Full hFull).
Local Notation cls d := (@nu_flat_chain_class R h2 n Full hFull nu d).

(** Source for [nu_deformation_in_class]: a representative
    satisfies the given class predicate in the actual quotient
    of Federer 4.2.26, pp. 424–426. *)
Definition nu_deformation_in_class d (P : set (Group d)) (T : C d) :=
  exists z, ordinary d z = T /\ P (cls d z).

Local Notation rectMod d :=
  (nu_deformation_in_class (@nu_rect_classes R h2 n Full hFull nu d)).
Local Notation integralMod d :=
  (nu_deformation_in_class (@nu_integral_classes R h2 n Full hFull nu d)).
Local Notation polyMod d :=
  (nu_deformation_in_class (@nu_polyhedral_classes R h2 n Full hFull nu d)).
Local Notation polyInt d :=
  (@is_integral_polyhedral_current R h2 n d Full hFull).

(** Source for [nu_deformation_positive_conclusions]: the
    positive-degree conclusions of (4.2.9)^nu on p. 431, using
    (1), (2), (4) and (5) of 4.2.9, p. 406. The polyhedral
    representative itself can be chosen in the stated skeleton
    with its actual boundary in the lower skeleton. *)
Record nu_deformation_positive_conclusions j (e : R)
    (T P Q : C j.+1) (S : C j.+2) : Prop := {
  (** Source: decomposition and classes in (4.2.9)^nu, p. 431. *)
  nu_deformation_positive_parts :
    [ /\ polyInt j.+1 P, flatMod j.+1 Q, flatMod j.+2 S &
      cong j.+1 T (P + Q + bd j.+1 S) ];
  (** Source: (4.2.9)^nu, p. 431, and 4.2.9(2), p. 406. *)
  nu_deformation_positive_mass :
    [ /\ (Mnu j.+1 P * ((e ^+ j.+1)^-1)%:E <=
        (gamma j.+1)%:E * (Mnu j.+1 T * ((e ^+ j.+1)^-1)%:E +
          Mnu j (bd j T) * ((e ^+ j)^-1)%:E))%E,
      (Mnu j (bd j P) * ((e ^+ j)^-1)%:E <=
        (gamma j.+1)%:E * (Mnu j (bd j T) * ((e ^+ j)^-1)%:E))%E,
      (Mnu j.+1 Q * ((e ^+ j.+1)^-1)%:E <=
        (gamma j.+1)%:E * (Mnu j (bd j T) * ((e ^+ j)^-1)%:E))%E &
      (Mnu j.+2 S * ((e ^+ j.+2)^-1)%:E <=
        (gamma j.+1)%:E * (Mnu j.+1 T * ((e ^+ j.+1)^-1)%:E))%E ];
  (** Source: (4.2.9)^nu, p. 431, and 4.2.9(4), p. 406. *)
  nu_deformation_positive_support :
    sptNu j.+1 P `|` sptNu j.+2 S `<=`
      tube (sptNu j.+1 T) (2 * n%:R * e) /\
    sptNu j (bd j P) `|` sptNu j.+1 Q `<=`
      tube (sptNu j (bd j T)) (2 * n%:R * e);
  (** Source: the cubical form in 4.2.9(5), p. 406, as used in
      the modulo-nu deformation of p. 431. *)
  nu_deformation_positive_skeleton :
    spt j.+1 P `<=` grid e j.+1 /\ spt j (bd j P) `<=` grid e j;
  (** Source: (6)^nu in 4.2.26, p. 431. *)
  nu_deformation_positive_integral :
    integralMod j.+1 T -> integralMod j.+1 Q /\ integralMod j.+2 S;
  (** Source: (7)^nu in 4.2.26, p. 431. *)
  nu_deformation_positive_rectifiable_boundary :
    rectMod j (bd j T) -> integralMod j.+1 Q;
  (** Source: (8)^nu in 4.2.26, p. 431. *)
  nu_deformation_positive_polyhedral_boundary :
    polyMod j (bd j T) -> polyMod j.+1 Q;
  (** Source: (9)^nu in 4.2.26, p. 431. *)
  nu_deformation_positive_polyhedral :
    polyMod j.+1 T -> polyMod j.+2 S
}.

(** Source for [nu_deformation_zero_conclusions]: the
    degree-zero conclusions of (4.2.9)^nu on p. 431 and
    4.2.9(1), (3)–(6), (9), pp. 406 and 408. The chain Q is zero. *)
Record nu_deformation_zero_conclusions (e : R) (T P : C 0%N)
    (S : C 1%N) : Prop := {
  (** Source: decomposition and classes in (4.2.9)^nu, p. 431. *)
  nu_deformation_zero_parts :
    [ /\ polyInt 0%N P, flatMod 1%N S & cong 0%N T (P + bd 0%N S) ];
  (** Source: (4.2.9)^nu, p. 431, and 4.2.9(3), p. 406. *)
  nu_deformation_zero_mass :
    (Mnu 0%N P <= Mnu 0%N T)%E /\
    (Mnu 1%N S * (e^-1)%:E <= (gamma 0%N)%:E * Mnu 0%N T)%E;
  (** Source: (4.2.9)^nu, p. 431, and 4.2.9(4), p. 406. *)
  nu_deformation_zero_support :
    sptNu 0%N P `|` sptNu 1%N S `<=` tube (sptNu 0%N T) (2*n%:R*e);
  (** Source: 4.2.9(5), p. 406, for the chosen point chain. *)
  nu_deformation_zero_skeleton : spt 0%N P `<=` grid e 0%N;
  (** Source: (6)^nu in 4.2.26, p. 431. *)
  nu_deformation_zero_integral : integralMod 0%N T -> integralMod 1%N S;
  (** Source: (9)^nu in 4.2.26, p. 431. *)
  nu_deformation_zero_polyhedral : polyMod 0%N T -> polyMod 1%N S
}.

(** Source for [nu_deformation_theorem_statement]: Federer
    (4.2.9)^nu, p. 431, in every degree. *)
Definition nu_deformation_theorem_statement m : Prop :=
  (0 < nu)%N ->
  match m with
  | 0%N => forall (T : C 0%N) (e : R),
      flatMod 0%N T -> (Nnu 0%N T < +oo)%E -> 0 < e ->
      exists (P : C 0%N) (S : C 1%N), nu_deformation_zero_conclusions e T P S
  | j.+1 => forall (T : C j.+1) (e : R),
      flatMod j.+1 T -> (Nnu j.+1 T < +oo)%E -> 0 < e ->
      exists (P Q : C j.+1) (S : C j.+2),
        nu_deformation_positive_conclusions e T P Q S
  end.
End NuDeformationStatement.
