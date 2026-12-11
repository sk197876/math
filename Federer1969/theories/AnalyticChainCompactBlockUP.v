(** Federer (1969), 4.2.28, p. 433. The compact analytic
    blocks whose signed orientation currents generate
    compact analytic chains. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm NormDifferentialUP HilbertFormCompactness
  FunctionalAnalyticSubmanifoldUP CurrentSpaces SubmanifoldOrientationCurrentUP
  AnalyticChainOrientationField.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [is_analytic_compact_block]: a compact
    block in Federer 4.2.28, p. 433 is a component of a
    functional analytic presentation with compact closure
    in the defining open set and one of its two orientations. *)
Definition is_analytic_compact_block (R : realType)
    (h2 : (1 + 1 : R) != 0) n m (W : set (R_n R n))
    (hW : forall x, W x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) W x)
    (T : @current_space R h2 n W hW m) : Prop :=
  let X := R_n R n in
  let NX := inner_norm (@euclidean_inner_productP R n) in
  let XT := real_norm_metric_space (inner_norm_real_norm
    (@euclidean_inner_productP R n)) in
  exists (U S : set X) (b : X) (f : 'I_(n - m) -> X -> R) (g : X -> R)
    (hP : @is_functional_analytic_presentation R n m U S f g),
    let C := @connected_component XT S b in
    S b /\ U `<=` W /\ @compact XT (@closure XT C) /\
      @closure XT C `<=` U /\
    exists (D : X -> 'I_(n - m) -> Hom X R^o) (c : R),
      (forall x, U x -> forall i,
        has_norm_differential NX (fun t : R^o => `|t|) U (f i) x (D x i)) /\
      (c = 1 \/ c = -1) /\
      @is_submanifold_orientation_current R h2 n m W hW C
        (fun x => c *: @analytic_block_field R h2 n m hP.1 D C x) T.
