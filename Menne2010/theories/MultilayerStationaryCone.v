(** Menne (2010), proof of Lemma 3.11, pp. 385–386. Each
    central layer contributes its multiplicity times the volume
    of the shifted ball. The transverse cone condition on the
    centres makes these layer contributions disjoint. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom EuclideanBallVolume HausdorffMeasure HausdorffIsometricBijection MeasureUP MeasureBasic
  MeasureFiniteAdditivity MetricClosedBalls CoveringFamilyUP MetricSubsetBackground.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import MultilayerStatements CentralPlaneConeMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerStationaryCone.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation H := (@hausdorff_measure R X k).
Local Notation omega := (euclidean_unit_ball_volume R k).
Variable T : projection_grassmann R n k.
Local Notation P := (set_val T : Hom E E).
Local Notation L x := [set y : X | P (y-x) = y-x].
Local Notation C s x z t := (@menne_cone_part R k l T s x z t).

Lemma menne_3_11_cone_slice_volume (s : R) (x z : X) (t : R) :
  (0 < k)%N -> s < 1 -> 0 < t -> P (z-x) = z-x ->
  H (L x `&` C s x z t) = (omega*t^+k)%:E.
Proof.
move=> k0 s1 t0 z_in_plane.
pose A := [set y : X | P y = y /\ mdist (z-x : X) y < t /\ s*N y < N (P y)].
pose translate (y : X) : X := y+x.
pose back (y : X) : X := y-x.
have cancel1 : cancel translate back by move=> y; rewrite /translate /back addrK.
have cancel2 : cancel back translate by move=> y; rewrite /translate /back subrK.
have distance a b : mdist (translate a) (translate b) = mdist a b.
  by rewrite !inner_metric_distanceE /translate opprD addrACA addrN addr0.
have move_centre y : mdist z (translate y) = mdist (z-x : X) y.
  by rewrite -{1}(cancel2 z) distance.
have image : translate @` A = L x `&` C s x z t.
  apply/seteqP; split=> y.
  - move=> [w [plane [ball cone]] <-].
    split.
    + by change (P (back (translate w)) = back (translate w)); rewrite cancel1.
    + change (mdist z (translate w) < t /\ s*N (back (translate w)) < N (P (back (translate w)))).
      by rewrite move_centre cancel1; split.
  - move=> [plane [ball cone]].
    exists (back y); last exact: cancel2.
    split; first exact: plane.
    split; last exact: cone.
    by rewrite -move_centre cancel2.
rewrite -image (@hausdorff_bijective_isometry_invariance R X X translate back cancel1 cancel2 distance).
exact: (@menne_central_plane_cone_mass R k n T (z-x) t s k0 z_in_plane t0 s1).
Qed.

Lemma menne_3_11_disjoint_central_layers (s : R) (x y : X) :
  s < 1 -> x != y -> N (P (y-x)) <= s*N (y-x) ->
  forall z, L x z -> L y z -> False.
Proof.
move=> s1 different slope z on_x on_y.
change (P (z-x) = z-x) in on_x.
change (P (z-y) = z-y) in on_y.
have fixed : P (y-x) = y-x.
  have -> : y-x = (z-x)-(z-y) by rewrite opprB [z-x]addrC addrACA addrN addr0 addrC.
  by rewrite -(hom_as_linearE P) linearB !hom_as_linearE on_x on_y.
have norm_pos : 0 < N (y-x).
  by rewrite inner_norm_gt0 subr_eq0 eq_sym.
have less : s*N (y-x) < N (y-x) by rewrite -{2}(mul1r (N (y-x))) ltr_pM2r.
by rewrite fixed leNgt less in slope.
Qed.

Theorem menne_3_11_stationary_central_cone_mass (F : {fset X}) (f : X -> X) (s t : R)
    (mu : set X -> \bar R) (theta : F -> nat) :
  (0 < k)%N -> s < 1 -> 0 < t -> is_measure mu ->
  (forall x y, x \in F -> y \in F -> N (P (y-x)) <= s*N (y-x)) ->
  (forall x, x \in F -> P (f x-x) = f x-x) ->
  (forall x, x \in F -> measure_measurable mu (L x `&` C s x (f x) t)) ->
  (forall i : F, mu (L (val i) `&` C s (val i) (f (val i)) t) =
    ((theta i)%:R%:E * H (L (val i) `&` C s (val i) (f (val i)) t))%E) ->
  ((((\sum_(i : F) theta i)%N)%:R * (omega*t^+k))%:E <=
    mu (\bigcup_(x in [set` F]) C s x (f x) t))%E.
Proof.
move=> k0 s1 t0 measure_mu transversal shifts measured mass.
pose A x := L x `&` C s x (f x) t.
have disjoint x y : x \in F -> y \in F -> x != y -> forall z, A x z -> A y z -> False.
  move=> Fx Fy different z [xz _] [yz _].
  exact: (menne_3_11_disjoint_central_layers s1 different (transversal x y Fx Fy) xz yz).
have subset : (\bigcup_(x in [set` F]) A x) `<=` \bigcup_(x in [set` F]) C s x (f x) t.
  by move=> z [x Fx [_ Az]]; exists x.
have comparison := @measure_mono R X mu measure_mu _ _ subset.
rewrite (@measure_finite_disjoint_additivity R X X mu measure_mu A F measured disjoint)
  big_seq_fsetE in comparison.
have value (i : F) : mu (A (val i)) = ((theta i)%:R*(omega*t^+k))%:E.
  by rewrite /A mass (menne_3_11_cone_slice_volume k0 s1 t0 (shifts _ (valP i))) EFinM.
have sum_value : (\sum_(i : F) mu (A (val i)))%E =
    (\sum_(i : F) (((theta i)%:R*(omega*t^+k))%:E))%E.
  by apply: eq_bigr=> i _; exact: value.
by rewrite sum_value sumEFin -big_distrl -natr_sum in comparison.
Qed.

End MultilayerStationaryCone.
