(** Menne (2010), proofs of Lemmas 3.6 and 3.11, pp. 382 and 385.
    The mass-bounded weak subsequence can be taken in the ambient
    Grassmann bundle before proving stationarity and integrality
    locally on the limiting union of balls. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology normedtype sequences.
From Federer Require Import EuclideanInnerProduct InnerMetric CompactSupportFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRadonMeasures
  AllardWeakTopology AllardWeakMetric AllardWeakConvergence AllardCountableDense AllardExtendedLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerWeakCompactness.
Variables (R : realType) (n k : nat).
Local Notation GB := (grassmann_bundle R n k).
Local Notation W := (allard_weak_space R GB).
Local Notation KC := (@compactly_supported_continuous_functions R GB).

Theorem menne_multilayer_bounded_mass_subsequence (V_ : nat -> W) (M : R) :
  0 <= M -> (forall j, is_varifold (V_ j)) -> (forall j, (V_ j setT <= M%:E)%E) ->
  exists (phi : nat -> nat) (V : W),
    [ /\ (forall j, (phi j < phi j.+1)%N), is_varifold V, (V setT <= M%:E)%E &
      forall f, KC f -> (fun j => (radon_value (V_ (phi j)) f : R^o)) @ \oo --> (radon_value V f : R^o) ].
Proof.
move=> M0 varifolds mass.
have [Q [countable_Q dense_Q]] := @grassmann_bundle_separable R n k.
have local_GB := @grassmann_bundle_locally_compact R n k.
have [l [D [d [DK Dl l01 approx Dd]]]] :=
  @new_countable_dense_enumeration R GB Q countable_Q dense_Q local_GB.
pose G : set (set GB) := [set setT].
pose bound (_ : set GB) := M.
pose family := [set V : set GB -> \bar R | is_allard_radon_measure V /\
  forall U, G U -> (V U <= (bound U)%:E)%E].
have open_G U : G U -> open U by move=> ->; exact: openT.
have cover : [set: GB] `<=` \bigcup_(U in G) U by move=> x _; exists setT.
have [_ _ _ subsequence] := @new_weak_metric R GB Q countable_Q dense_Q local_GB
  l D d DK Dl l01 approx Dd G bound family open_G cover (fun _ _ => M0) erefl.
have in_family j : family (V_ j).
  have [measure_j radon_j] := varifolds j.
  split; first exact: allard_2_6_2_federer_to_allard measure_j radon_j.
  by move=> U ->; exact: mass.
have [phi [V [increasing [radon_V mass_V] converges]]] := subsequence V_ in_family.
have [measure regular] := @allard_2_6_2_allard_to_federer R GB Q V countable_Q dense_Q local_GB radon_V.
exists phi, V; split.
- exact: increasing.
- by split.
- exact: mass_V setT erefl.
- exact: (@allard_2_6_2_b R GB (fun j => V_ (phi j)) V).1 converges.
Qed.

End MultilayerWeakCompactness.

Section MultilayerWeightWeakBounds.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variables (V_ : nat -> set GB -> \bar R) (V : set GB -> \bar R).

Theorem menne_multilayer_weight_weak_bounds :
  (forall j, is_varifold (V_ j)) -> is_varifold V ->
  (forall f : GB -> R, compactly_supported_continuous_functions f ->
    (fun j => (radon_value (V_ j) f : R^o)) @ \oo --> (radon_value V f : R^o)) ->
  (forall G : set X, open G -> (varifold_weight V G <= limn_einf (fun j => varifold_weight (V_ j) G))%E) /\
  (forall C : set X, compact C -> (limn_esup (fun j => varifold_weight (V_ j) C) <= varifold_weight V C)%E).
Proof.
move=> is_V_ is_V tests.
have weak := (@allard_2_6_2_b R GB V_ V).2 tests.
have radon (W : set GB -> \bar R) : is_varifold W -> is_allard_radon_measure W.
  by move=> [measure regular]; exact: allard_2_6_2_federer_to_allard measure regular.
have [Q [countable_Q dense_Q]] := @grassmann_bundle_separable R n k.
have [lower upper] := (@allard_2_6_2_c R GB Q countable_Q dense_Q (@grassmann_bundle_locally_compact R n k)
  V_ V (fun j => radon _ (is_V_ j)) (radon _ is_V)).1 weak.
split.
- move=> G open_G.
  have open_base := (continuousP pi).1 (@grassmann_bundle_point_continuous R n k) G open_G.
  exact: lower _ open_base.
- move=> C compact_C.
  have compact_base : compact (pi @^-1` C) := @grassmann_bundle_point_proper R n k C compact_C.
  exact: upper (pi @^-1` C) compact_base.
Qed.

End MultilayerWeightWeakBounds.
