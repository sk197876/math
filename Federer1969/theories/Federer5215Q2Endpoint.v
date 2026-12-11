(** Federer (1969), 5.2.15, pp. 554–557, the case q = 2, conditional on
    the assertion of 5.2.14, p. 552: under hypotheses (1)–(6) with
    q = 2, conclusion (7) and maps Omega_i with (8)–(10) exist. The
    local estimate of pp. 555–557 is [regularity_q2_local]; the
    assembly is [federer_5_2_15_q2_of_local]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts InnerProductUP InnerNorm
  InnerMetric HilbertFormCompactness ProductInner RealNormUP NormMetric
  SymmetricForms RegularityStatement Federer5215Q2 RegularityQ2Local.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Federer5215Q2Endpoint.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation P := ((X * Y) * H)%type.

(** Source for [federer_5_2_15_q2_of_5_2_14]: Federer 5.2.15, p. 554,
    for q = 2, with the proof of pp. 555–557, assuming the assertion
    of 5.2.14, p. 552. *)
Theorem federer_5_2_15_q2_of_5_2_14 (V : set P) (G : P -> R^o)
    (U : set X) (f : X -> Y) (delta : R) (A : X -> S_m H R^o 2) :
  federer_5_2_14_holds R m k ->
  federer_5_2_15_hypotheses 2 V G U f delta A ->
  is_holder_jet_class hY U f 2 delta /\
    exists Om, federer_5_2_15_omega 2 V G U f A Om.
Proof.
move=> h5214 hyp.
exact: federer_5_2_15_q2_of_local hyp (regularity_q2_local h5214 hyp).
Qed.
End Federer5215Q2Endpoint.
