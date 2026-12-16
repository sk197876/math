(** OpenAI (2026), Lemma 2.5. Extend a field in a
    coordinate neighbourhood for use in Lemma 2.2. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom RealNormUP NormMetric NormDifferentialUP
  NormRegularity GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  NormBoundedLinearTopology HilbertFormCompactness.
From Federer Require Import NormClassOneUP NormRegularityOperations NormRegularityBilinear
  NormDifferentialLocal NormDifferentialDirectional SmoothCompactSet
  EllipticClassOneTestSupport EuclideanClosedSupportTubeNorm
  EuclideanDistributionMeasureContext NormClassZeroTopology.
From Allard Require Import AllardRadialSmoothLocalisation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FieldLocalisation.
Variables (R : realType) (n : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation V := (R_n R n).
Local Notation H := (Hom V V).
Local Notation X := (inner_metric_space hB).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation T := (real_norm_metric_space GN).
Variables (W K S : set X) (g : V -> V) (F : V -> H).

(** Source for [aer_field_localisation]: blueprint lt:scalar.
    Multiply by a cutoff which equals one in a neighbourhood
    of K. The derivative of the extended field on K is the
    original derivative, independently of the cutoff. *)
Lemma aer_field_localisation :
  open W -> compact K -> K `<=` W -> is_norm_class_one_field N N W g F ->
  (forall x, S x -> W x -> ~ K x -> g x = 0) ->
  exists (u : V -> V) (D : V -> H),
    [ /\ is_norm_class_one_field N N setT u D,
      forall x, K x -> u x = g x /\ D x = F x &
      forall x, S x -> ~ K x -> u x = 0 ].
Proof.
move=> ow ck kw field off.
have [chi [dchi [O [C [M [[oo [ko one]] [cc [cw cut0]] _ [smo _] _]]]]]] :=
  @allard_radial_smooth_localisation R n W K ow ck kw.
pose u x := chi x *: g x.
have cg := (@norm_class_firstP R V V N N GN GN W g).2 (ex_intro _ F field).
have cs := norm_class_open_restriction (fun x (_ : W x) => I)
  (fun x wx => (norm_class_continuous cg wx).1) (smo 1%N).
have cu := @norm_class_scalar_product R V V N N GN GN W chi g 1 cs cg.
have out x (nx : ~ C x) : u x = 0 by rewrite /u (cut0 x nx).1 scale0r.
pose patch := @Build_smooth_compact_set R V N GN W C cw
  ((inner_norm_compact_topology_iff hB C).1 cc).
have global := @elliptic_class_one_test_whole_extension R n n W patch u cu out.
have [D du] := (@norm_class_firstP R V V N N GN GN setT u).1 global.
exists u,D; split=> //.
- have same x (ix : (O `&` W) x) : u x = g x.
    by rewrite /u (one x ix.1) scale1r.
  move=> x kx; have ix : (O `&` W) x := conj (ko x kx) (kw x kx).
  split; first exact (same x ix).
  have oi : @open T (O `&` W) := (continuousP _).1
    (@euclidean_distribution_norm_to_inner R n) _ (openI oo ow).
  have ii := (norm_domain_interior_neighbourhood GN (O `&` W) x).2
    (open_nbhs_nbhs (conj oi ix)).
  have de := norm_differential_restrict (fun y (_ : (O `&` W) y) => I) ii
    (norm_class_one_differential du I).
  have df := norm_differential_restrict (@subIsetr X O W) ii
    (norm_class_one_differential field ix.2).
  exact (norm_differential_unique GN GN (norm_differential_domain_agreement GN same de) df).
move=> x sx nx; case: (pselect (C x))=> cx; last exact (out x cx).
by rewrite /u (off x sx (cw x cx) nx) scaler0.
Qed.
End FieldLocalisation.
