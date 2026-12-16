(** Menne (2010), proof of Lemma 3.12(2), p. 388. The small closed
    balls about the additional point lie inside the component of a
    nearest centre. Translate their weights with that component. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm Hom MetricClosedBalls CoveringFamilyUP MeasureBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifoldSimilarity AllardVarifoldBlowup.
From Menne2010 Require Import MultilayerTranslatedSum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerHeightPointTransport.
Variables (R : realType) (n k j : nat).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation K x p := (@metric_closed_ball R X x p).
Variables (O : 'I_j -> set X) (shift : 'I_j -> E) (V : set GB -> \bar R).
Local Notation g i := (fun x : X => (x+shift i : X)).
Local Notation O' := (@menne_translated_component R n j O shift).
Local Notation W := (@menne_translated_sum R n k j O shift V).

Lemma menne_3_12_component_closed_ball_mass (i : 'I_j) (y : X) (p : R) :
  is_varifold V -> (forall l, i <> l -> O' i `&` O' l = set0) -> K y p `<=` O i ->
  varifold_weight W (K (g i y) p) = varifold_weight V (K y p).
Proof.
move=> is_V disjoint inside.
have preimage : g i @^-1` K (g i y) p = K y p.
  apply/seteqP; split=> z; rewrite /preimage /metric_closed_ball /mkset /= !inner_metric_distanceE;
    by rewrite opprD addrACA addrN addr0.
have inside' : K (g i y) p `<=` O' i.
  move=> z near; rewrite /menne_translated_component /mkset.
  apply: inside.
  by rewrite -preimage /preimage /mkset /= subrK.
have bundle_inside : (pi @^-1` K (g i y) p) `<=` (pi @^-1` O' i).
  by move=> z near; exact: (inside' z.1 near).
rewrite varifold_weightE (@menne_3_6_translated_sum_agrees R n k j O shift V i _ is_V disjoint bundle_inside).
rewrite /menne_translated_piece varifold_weightE.
congr V.
have same : (fun z : GB => ((g i z.1,z.2) : GB)) @^-1` (pi @^-1` K (g i y) p) = pi @^-1` (K y p).
  apply/seteqP; split=> z.
  - change ((g i @^-1` K (g i y) p) z.1 -> K y p z.1); by rewrite preimage.
  - change (K y p z.1 -> (g i @^-1` K (g i y) p) z.1); by rewrite preimage.
rewrite same setIidl //.
by move=> z near; exact: (inside z.1 near).
Qed.

End MultilayerHeightPointTransport.

Section MultilayerHeightPointSimilarity.
Variables (R : realType) (n k : nat) (c : R).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation K x p := (@metric_closed_ball R X x p).
Local Notation h := (@allard_similarity R n c 0).

Lemma menne_3_12_scaled_point_ball_mass (V : set GB -> \bar R) (y : X) (p : R) :
  0 < c -> is_varifold V ->
  varifold_weight (@varifold_blowup R n k V 0 c) (K (h y) (c * p)) =
    ((c^+k)%:E * varifold_weight V (K y p))%E.
Proof.
move=> c0 is_V.
have preimage : h @^-1` K (h y) (c * p) = K y p.
  apply/seteqP; split=> z;
    by rewrite /preimage /metric_closed_ball /mkset /= (@allard_similarity_distance R n c 0 c0 y z) ler_pM2l.
have weight A : varifold_weight (@varifold_blowup R n k V 0 c) A =
    ((c^+k)%:E * varifold_weight V (h @^-1` A))%E.
  by rewrite !varifold_weightE (@allard_blowup_similarity R n k c 0 c0 V is_V).
by rewrite weight preimage.
Qed.

End MultilayerHeightPointSimilarity.

Section MultilayerHeightRelocatedPoint.
Variables (R : realType) (n k : nat) (I J : Type).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Variable T : projection_grassmann R n k.
Local Notation P := (set_val T : Hom E E).
Variables (a : I -> X) (component : I -> J) (shift : J -> E).
Local Notation b i := ((a i+shift (component i)) : X).

Theorem menne_3_12_relocated_point_separation (i0 : I) (y : X) (h s : R) :
  0 <= s -> mdist (a i0) y <= 1/2 ->
  (forall i, h <= mdist (a i) y /\ N (P (y-a i)) < s*N (y-a i)) ->
  (forall i, P (b i) = 0) ->
  (forall i j, component i <> component j -> 2 <= mdist (b i) (b j)) ->
  let y' := (y+shift (component i0) : X) in
  mdist (b i0) y' = mdist (a i0) y /\
  forall i, h <= mdist (b i) y' /\ N (P (y'-b i)) < s*N (y'-b i).
Proof.
move=> s0 y_near original flat apart y'.
have same_difference i : component i = component i0 -> (y'-b i : E) = y-a i.
  by move=> equal; rewrite /y' equal opprD addrACA addrN addr0.
have same_distance i : component i = component i0 -> mdist (b i) y' = mdist (a i) y.
  by move=> equal; rewrite (metric_sym (b i) y') (metric_sym (a i) y) !inner_metric_distanceE same_difference.
have projected i : P (y'-b i) = P y'.
  by rewrite -(hom_as_linearE P) linearB !hom_as_linearE flat subr0.
split; first exact: same_distance erefl.
move=> i; case: (pselect (component i = component i0))=> same.
- by rewrite (same_distance i same) (same_difference i same).
- have relocated_separation := apart i i0 same.
  have triangle := metric_triangle (b i) y' (b i0).
  rewrite (metric_sym y' (b i0)) (same_distance i0 erefl) in triangle.
  have farther : mdist (a i0) y <= mdist (b i) y' by lra.
  have [lower slope] := original i0.
  split; first exact: le_trans lower farther.
  rewrite projected -(projected i0) (same_difference i0 erefl).
  apply: lt_le_trans slope _.
  apply: (@ler_wpM2l R s s0).
  by move: farther; rewrite (metric_sym (a i0) y) (metric_sym (b i) y') !inner_metric_distanceE.
Qed.

End MultilayerHeightRelocatedPoint.
