(** Federer (1969), 4.2.2, p. 398: "If T is rectifiable, so are
    f_{#u}T and H_u(f,g)T", the part concerning H_u(f,g)T, without
    additional hypotheses.  The conditional theorems of
    AdmissibleDeformationChainRectifiable.v assume
    [current_time_product_rectifiable_law]; this law is proved in
    AdmissibleDeformationIntervalProductRectifiable.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct NormOpenDomainLaws CurrentSpaces
  IntegralCurrentClassesUP
  AdmissibleDeformationUP AdmissibleDeformationChainValue
  AdmissibleDeformationChainRectifiableReduction
  AdmissibleDeformationChainRectifiable
  AdmissibleDeformationIntervalProductRectifiable.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section AdmissibleDeformationChainRectifiableFull.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R k).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullY :=
  (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Variables f g : X -> Y.
Hypothesis hf : is_admissible_function u f.
Hypothesis hg : is_admissible_function u g.
Variable m : nat.
Variable T : @current_space R h2 n Full hFull m.

(** Source for [admissible_degree_deformation_chain_rectifiable]: if T
    is rectifiable, so is H_u(f,g)T, Federer 4.2.2, p. 398. *)
Theorem admissible_degree_deformation_chain_rectifiable
    (hT : is_admissible_degree_current u T) :
  @is_rectifiable_current R h2 n Full hFull m T ->
  @is_rectifiable_current R h2 k FullY hFullY (1 + m)%N
    (admissible_degree_deformation_chain hu hf hg hT).
Proof.
exact: (@admissible_degree_deformation_chain_rectifiable_from_product R h2 n
  k u hu f g hf hg m T hT (@current_time_product_rectifiable_law_holds R h2 n)).
Qed.

(** Source for [admissible_deformation_chain_rectifiable]: if the u
    admissible current T is rectifiable, so is H_u(f,g)T, Federer
    4.2.2, p. 398. *)
Theorem admissible_deformation_chain_rectifiable
    (hA : is_admissible_current u T) :
  @is_rectifiable_current R h2 n Full hFull m T ->
  @is_rectifiable_current R h2 k FullY hFullY (1 + m)%N
    (admissible_deformation_chain hu hf hg hA).
Proof.
exact: (@admissible_deformation_chain_rectifiable_from_product R h2 n k u hu
  f g hf hg m T hA (@current_time_product_rectifiable_law_holds R h2 n)).
Qed.
End AdmissibleDeformationChainRectifiableFull.
