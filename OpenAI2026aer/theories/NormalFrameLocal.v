(** OpenAI (2026), Lemma 2.10. Localisation of an operator field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom RealNormUP NormMetric NormDifferentialUP
  NormRegularity GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  NormBoundedLinearTopology HilbertFormCompactness.
From Federer Require Import NormClassOneUP NormRegularityOperations NormRegularityBilinear NormRegularityLocal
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

Section NormalFrameLocal.
Variables (R : realType) (n : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation V := (R_n R n).
Local Notation H := (Hom V V).
Local Notation X := (inner_metric_space hB).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation T := (real_norm_metric_space GN).
Variables (Y : lmodType R) (NY : Y -> R) (GY : is_real_norm NY).
Variables (W K : set X) (g : V -> Y) (F : V -> Hom V Y).

(** Source for [aer_normal_frame_localisation]: blueprint eq:st:frame-class,
    eq:lt:height-normal. Extend a field from a chart without
    changing its differential on the working compact set.
    The scalar cutoff preserves every linear constraint on
    the values of the field. *)
Lemma aer_normal_frame_localisation :
  open W -> compact K -> K `<=` W -> is_norm_class_one_field N NY W g F ->
  exists (u : V -> Y) (D : V -> Hom V Y),
    [ /\ is_norm_class_one_field N NY setT u D,
      forall x, K x -> u x = g x /\ D x = F x &
      forall x, exists a : R, u x = a *: g x ].
Proof.
move=> ow ck kw field.
have [chi [dchi [O [C [M [[oo [ko one]] [cc [cw cut0]] _ [smo _] _]]]]]] :=
  @allard_radial_smooth_localisation R n W K ow ck kw.
pose u x := chi x *: g x.
have cg := (@norm_class_firstP R V Y N NY GN GY W g).2 (ex_intro _ F field).
have cs := norm_class_open_restriction (fun x (_ : W x) => I)
  (fun x wx => (norm_class_continuous cg wx).1) (smo 1%N).
have cu := @norm_class_scalar_product R V Y N NY GN GY W chi g 1 cs cg.
have out x (nx : ~ C x) : u x = 0 by rewrite /u (cut0 x nx).1 scale0r.
have global : norm_class GN GY setT u 1%N.
  apply: norm_class_local_representatives=> x _.
  case: (pselect (C x))=> cx.
  - exists W,u; split; first exact (cw x cx).
    exact (conj (fun _ _ => I) (conj cu (fun _ _ => erefl))).
  have op : @open T (~` C) := closed_openC (compact_closed (@metric_hausdorff R _)
    ((inner_norm_compact_topology_iff hB C).1 cc)).
  exists (~` C),(fun _ => 0); split=> //.
  split; first exact (fun _ _ => I).
  split; last by move=> y ny; rewrite out.
  exact (@norm_class_constant R V Y N NY GN GY (~` C) 0 1
    (fun y ny => (norm_domain_interior_neighbourhood GN _ y).2 (op y ny))).
have [D du] := (@norm_class_firstP R V Y N NY GN GY setT u).1 global.
exists u,D; split=> //; last by move=> x; exists (chi x).
have same x (ix : (O `&` W) x) : u x = g x.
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
exact (norm_differential_unique GN GY (norm_differential_domain_agreement GN same de) df).
Qed.
End NormalFrameLocal.
