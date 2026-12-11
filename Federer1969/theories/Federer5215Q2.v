(** Federer (1969), 5.2.15, pp. 554–557, the case q = 2, reduced to
    the local estimate of pp. 555–557. Suppose that every point b of U
    has a ball B(b, r) in U on which D_i f is of class 1 and D D_i f
    satisfies a Hoelder condition with exponent delta. Then f is of
    class 2 with Hoelder second jet on compact subsets of U, which is
    5.2.15(7), and the maps Omega_i of 5.2.15(9), p. 554, satisfy
    5.2.15(8); the recursion (10) is vacuous for q = 2. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts InnerProductUP InnerNorm
  InnerMetric HilbertFormCompactness ProductInner RealNormUP NormMetric
  NormDifferentialUP NormRegularity HolderConstant SymmetricForms
  CoveringFamilyUP
  CurrentMapDifferential RegularityStatement RegularityJetPartials
  RegularityOmega RegularityEquationByParts RegularityHolderTwoLocal
  RegularityOmegaClass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Federer5215Q2.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation D := (@current_map_differential R m k).
Local Notation B := (@metric_open_ball R T).
Local Notation e := (@coordinate_basis R m).

(** Source for [federer_5_2_15_q2_of_local]: Federer 5.2.15(7)–(10),
    pp. 554–557, for q = 2: the local Hoelder estimate of D D_i f on
    balls in U gives (7), and Omega_i of (9) satisfies (8). *)
Theorem federer_5_2_15_q2_of_local (V : set P) (G : P -> R^o)
    (U : set X) (f : X -> Y) (delta : R) (A : X -> S_m H R^o 2) :
  federer_5_2_15_hypotheses 2 V G U f delta A ->
  (forall (i : 'I_m) (b : T), U b -> exists r beta : R,
    0 < r /\ B b r `<=` U /\
    norm_class GX GY (B b r) (fun x => D U f x (e i)) 1%N /\
    is_holder_bound (B b r)
      (D (B b r) (fun x => D U f x (e i)) : T -> TH) delta beta) ->
  is_holder_jet_class hY U f 2 delta /\
    exists Om, federer_5_2_15_omega 2 V G U f A Om.
Proof.
move=> hyp hloc.
have [_ [_ [_ [hUo [hf1 [hd0 _]]]]]] := hyp.
have h7 := regularity_holder_jet_two_local hd0 hUo hf1 hloc.
have hf2 : norm_class GX GY U f 2 := h7.1.
split=> //; exists (regularity_omega V G U f A); split; [|split].
- move=> s /andP [h1 h2].
  case: s h1 h2 => [|i [|j s]] // _ _.
  split; first exact: regularity_omega_first_class hyp hf2.
  move=> theta hT; exact (regularity_omega_equation_first hyp hf2 i hT).
- move=> i x sigma hx; exact: regularity_omega_first_value.
- by move=> s i x sigma /andP [h1 h2]; move: (leq_trans h1 h2).
Qed.

End Federer5215Q2.
