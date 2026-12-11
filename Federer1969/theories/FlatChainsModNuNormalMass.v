(** Federer (1969), 4.2.26, p. 429: the normal mass modulo nu.
    "Whenever T in F_m(U) we define N^nu(T) = M^nu(T) + M^nu(boundary
    T) if m > 0, N^nu(T) = M^nu(T) if m = 0.  Since the functions M^nu
    and N^nu are constant on each congruence class modulo nu, they
    induce functions on F^nu_m(U), which will be denoted by the same
    symbols."  The file defines N^nu, proves that congruence modulo nu
    is preserved by the boundary (4.2.26, p. 426: boundary induces a
    homomorphism of F^nu_m(U)), that N^nu is constant on congruence
    classes, and defines the induced functions on F^nu_m(U)
    (nu_flat_chain_group of FlatChainsModNuCongruence.v) with their
    values on the cosets (T)^nu. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology ereal lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentMassSealed
  CurrentMassBasic IntegralCurrentClassesUP IntegralCurrentGroupSpaces
  AdditiveSubgroupRepresentationUP FlatChainsModNuFactor FlatChainsModNuSize
  FlatChainsModNuBoundary FlatChainsModNuCongruence FlatChainsModNuMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuNormalMass.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable nu:nat.
Local Notation C p:=(@current_space R h2 n U hU p).
Local Notation bd p T:=(@current_boundary R h2 n p U hU T).
Local Notation Fnu E p T:=(@nu_flat_size R h2 n U hU E nu p T).
Local Notation Cong p T S:=(@nu_congruent R h2 n U hU nu p T S).
Local Notation Mnu p T:=(@nu_mass R h2 n U hU nu p T).
Local Notation GG d:=(@global_integral_flat_current_group R h2 n d U hU).
Local Notation ginc d:=
  (@global_integral_flat_current_inclusion R h2 n d U hU).

(** Source for [nu_normal_mass]: Federer 4.2.26, p. 429, "N^nu(T) =
    M^nu(T) + M^nu(boundary T) if m > 0, N^nu(T) = M^nu(T) if m = 0".
    Definition, for all currents. *)
Definition nu_normal_mass m : C m -> \bar R :=
  match m as d return C d -> \bar R with
  |0%N=>fun T=>Mnu 0%N T
  |j.+1=>fun T=>(Mnu j.+1 T+Mnu j (bd j T))%E
  end.

(** Source for [nu_congruent_boundary]: Federer 4.2.26, p. 426, "For
    m > 0, boundary induces a homomorphism of F^nu_m(U) into
    F^nu_(m-1)(U)": T_1 = T_2 mod nu implies boundary T_1 = boundary
    T_2 mod nu, by F^nu_K(boundary T) <= F^nu_K(T) (p. 424).
    Supporting lemma. *)
Lemma nu_congruent_boundary j (T1 T2:C j.+1):
  Cong j.+1 T1 T2->Cong j (bd j T1) (bd j T2).
Proof.
move=> [E hE]; exists E; apply/eqP; rewrite eq_le.
rewrite (@nu_flat_size_nonnegative R h2 n U hU E nu j) andbT -raddfB -hE.
exact: (@federer_4_2_26_boundary_bound R h2 n U hU E nu j (T1-T2)).
Qed.

(** Source for [federer_4_2_26_normal_mass_congruence]: Federer 4.2.26,
    p. 429, "the functions M^nu and N^nu are constant on each congruence
    class modulo nu".  Direct formalisation for N^nu (for M^nu see
    [federer_4_2_26_mass_congruence]). *)
Theorem federer_4_2_26_normal_mass_congruence m (T1 T2:C m):
  Cong m T1 T2->nu_normal_mass T1=nu_normal_mass T2.
Proof.
case: m T1 T2=> [|j] T1 T2 h /=; first exact: federer_4_2_26_mass_congruence.
rewrite (federer_4_2_26_mass_congruence h).
by rewrite (federer_4_2_26_mass_congruence (nu_congruent_boundary h)).
Qed.

(** Source for [nu_chain_mass]: Federer 4.2.26, p. 429, M^nu "induce[s]
    [a function] on F^nu_m(U), which will be denoted by the same
    symbol".  Definition, through a representative of the coset. *)
Definition nu_chain_mass m (q:@nu_flat_chain_group R h2 n U hU nu m):
  \bar R:=Mnu m (ginc m (repr q)).

(** Source for [nu_chain_normal_mass]: Federer 4.2.26, p. 429, N^nu
    "induce[s] [a function] on F^nu_m(U), which will be denoted by the
    same symbol".  Definition, through a representative of the coset. *)
Definition nu_chain_normal_mass m
    (q:@nu_flat_chain_group R h2 n U hU nu m) : \bar R :=
  nu_normal_mass (ginc m (repr q)).

(** Source for [nu_chain_class_repr]: Federer 4.2.26, p. 424, a
    representative of the coset (T)^nu is congruent to T modulo nu.
    Supporting lemma. *)
Lemma nu_chain_class_repr m (z:GG m):
  Cong m (ginc m (repr (@nu_flat_chain_class R h2 n U hU nu m z)))
    (ginc m z).
Proof.
apply/federer_4_2_26_chain_class_eq.
by rewrite /nu_flat_chain_class /pseudo_size_class reprK.
Qed.

(** Source for [federer_4_2_26_chain_masses]: Federer 4.2.26, p. 429,
    "Since the functions M^nu and N^nu are constant on each congruence
    class modulo nu, they induce functions on F^nu_m(U)": the induced
    functions take the values M^nu(T) and N^nu(T) at the coset (T)^nu
    of T in F_m(U).  Direct formalisation. *)
Theorem federer_4_2_26_chain_masses m (z:GG m):
  nu_chain_mass (@nu_flat_chain_class R h2 n U hU nu m z)=Mnu m (ginc m z)/\
  nu_chain_normal_mass (@nu_flat_chain_class R h2 n U hU nu m z)=
    nu_normal_mass (ginc m z).
Proof.
have h:=nu_chain_class_repr z; split.
  exact: federer_4_2_26_mass_congruence h.
exact: federer_4_2_26_normal_mass_congruence h.
Qed.

End NuNormalMass.
