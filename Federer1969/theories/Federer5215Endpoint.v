(** Federer (1969), 5.2.15, pp. 554–558: the regularity theorem,
    conditional only on the assertion of 5.2.14, p. 552. The local
    Hölder classes used in the induction step on p. 558, stated as
    [regularity_omega_holder_property], follow from the calculus of
    Hölder classes in [regularity_omega_holder_classes]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts InnerProductUP InnerNorm
  ProductInner ScalarInnerProduct SymmetricForms RegularityStatement
  RegularityOmega RegularityOmegaHolder Federer5215.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section Federer5215Endpoint.
Variables (R : realType) (m k : nat).

(** Source for [regularity_omega_holder_property_holds]: Federer
    5.2.15, p. 558, the induction step: the local Hölder classes of the
    coefficients, of Omega_s and of D_s f (3.1.11 and 5.2.1). *)
Lemma regularity_omega_holder_property_holds :
  @regularity_omega_holder_property R m k.
Proof.
move=> q V G U f delta A hq hyp hf.
exact: (regularity_omega_holder_classes hq hyp hf).
Qed.

(** Source for [federer_5_2_15_of_5_2_14]: Federer 5.2.15,
    pp. 554–558, assuming the assertion of 5.2.14, p. 552. *)
Theorem federer_5_2_15_of_5_2_14 :
  federer_5_2_14_holds R m k -> federer_5_2_15_statement R m k.
Proof.
move=> h5214.
exact: (federer_5_2_15_of_5_2_14_omega_holder h5214
  regularity_omega_holder_property_holds).
Qed.
End Federer5215Endpoint.
