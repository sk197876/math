(** OpenAI (2026), Lemma 8.1. A finite cover of the interior ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  MetricClosedBalls FiniteSeparatedMetricNetUP EuclideanClosedBallCompact EuclideanUniformBallPacking
  CharacteristicFunctionUP CharacteristicFunctionSealed.
From OpenAI2026aer Require Import BoundedMultiplicity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope card_scope.
Local Open Scope ring_scope.

Section InwardCover.
Variables (R : realType) (m : nat).
Local Notation V := (R_n R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation closed := (@metric_closed_ball R X).


(** Source for [aer_inward_hit]: blueprint eq:in:localscalar.
    Count a centre when its enlarged closed ball contains the
    point of evaluation. *)
Definition aer_inward_hit (l : R) (x y : X) :=
  if mdist x y <= l then (1:R) else 0.

(** Source for [aer_inward_cover]: blueprint eq:in:localscalar.
    Half balls cover the ball of radius t. The full balls carry
    the partition. Count overlaps on enlargements by L. *)
Record aer_inward_cover (r t l L : R) (k : nat) (z : 'I_k -> X) : Prop := {
  (** Source for [aer_inward_cover_range]: blueprint eq:in:localscalar. *)
  aer_inward_cover_range : forall i, N (z i) <= t;
  (** Source for [aer_inward_cover_hits]: blueprint eq:in:localscalar. *)
  aer_inward_cover_hits : forall x : X, N x <= t -> exists i, mdist (z i) x <= l/2;
  (** Source for [aer_inward_cover_total]: blueprint eq:in:localscalar. *)
  aer_inward_cover_total : (k%:R:R)* l^+m <= 8^+m*r^+m;
  (** Source for [aer_inward_cover_count]: blueprint eq:in:localscalar. *)
  aer_inward_cover_count : forall x, \sum_i aer_inward_hit (L* l) (z i) x <= (4*(L+1))^+m
}.

Variable l : R.
Hypothesis lp : 0 < l.

Section InwardSeparated.
Variable S : set X.
Hypothesis sep : forall x y, S x -> S y -> x != y -> l/2 < mdist x y.

(** Source for [aer_inward_packing]: blueprint eq:in:bulksigned.
    Compare the disjoint closed balls of radius one quarter
    of the mesh with a single enclosing ball. *)
Lemma aer_inward_packing (T : set X) (x : X) (a b : R) :
  T `<=` S -> 0 <= b -> a+l/4 <= b ->
  (forall z, T z -> mdist x z <= a) ->
  ((#|` fset_set T|)%:R : R)* l^+m <= (4*b)^+m.
Proof.
move=> sub bn room inside.
have small : 0 < l/4 by move: lp; lra.
have contain z (tz : T z) : closed z (l/4) `<=` closed x b.
  move=> y hy; exact (le_trans (metric_triangle x z y)
    (le_trans (lerD (inside _ tz) hy) room)).
have separate z w (tz : T z) (tw : T w) (ne : z != w) y :
    closed z (l/4) y -> closed w (l/4) y -> False.
  rewrite /metric_closed_ball /= => zy wy.
  have hi := metric_triangle z y w; rewrite (metric_sym y w) in hi.
  have lo := @sep z w (sub _ tz) (sub _ tw) ne.
  lra.
have bound := @euclidean_uniform_ball_packing_bound R m T (fun _ => l/4) x (l/4) b
  small bn (fun _ _ => lexx _) contain separate.
have four : 0 <= (4:R)^+m by rewrite exprn_ge0 ?ler0n.
have eqn : l/4*4 = l by rewrite divfK //; lra.
have scale : l^+m = (l/4)^+m*4^+m by rewrite -exprMn eqn.
rewrite scale mulrA [4*b]mulrC [(b*4)^+m]exprMn.
exact (ler_wpM2r four bound).
Qed.

(** Source for [aer_inward_overlap]: blueprint eq:in:bulkvariation.
    Compare the quarter balls whose centres lie in a fixed
    enlarged ball. The common volume factor cancels. *)
Lemma aer_inward_overlap (L : R) :
  finite_set S -> 0 <= L -> forall x : X,
    \sum_(z <- fset_set S) aer_inward_hit (L* l) z x <= (4*(L+1))^+m.
Proof.
move=> fs ln x.
pose A := fun z : X => closed z (L* l).
pose T := S `&` [set z | A z x].
have sub : T `<=` S by move=> z [sz _].
have bn := mulr_ge0 (addr_ge0 ln ler01) (ltW lp).
have room : L* l+l/4 <= (L+1)* l by rewrite mulrDl mul1r; move: lp; lra.
have inside z (tz : T z) : mdist x z <= L* l by rewrite metric_sym; exact tz.2.
have bound := aer_inward_packing sub bn room inside.
rewrite mulrA exprMn (ler_pM2r (exprn_gt0 m lp)) in bound.
have count := @aer_overlap_count R X X S A fs x.
pose chi := @CharacteristicFunction.value R X.
have eqn : \sum_(z <- fset_set S) aer_inward_hit (L* l) z x =
    \sum_(z <- fset_set S) chi (A z) x.
  apply: eq_bigr=> z _; rewrite /aer_inward_hit.
  case: ifP=> le.
  - have ax : A z x := le.
    by rewrite /chi (characteristic_on_set (@CharacteristicFunction.laws R X (A z)) ax).
  have out : ~ A z x by rewrite /A /metric_closed_ball /=; move/negP: le.
  by rewrite /chi (characteristic_off_set (@CharacteristicFunction.laws R X (A z)) out).
by rewrite eqn count.
Qed.
End InwardSeparated.

(** Source for [aer_inward_cover_exists]: blueprint eq:in:localscalar.
    Use a maximal separated net with the centres in the smaller
    ball. Both comparison estimates are independent of its radius. *)
Theorem aer_inward_cover_exists (r t L : R) :
  0 <= t <= r -> 0 <= L -> l <= r ->
  exists (k : nat) (z : 'I_k -> X), aer_inward_cover r t l L z.
Proof.
move=> /andP[tn tr] ln lr.
have hp : 0 < l/2 by move: lp; lra.
have [F [where0 apart cover]] := @compact_finite_separated_metric_net_exists R X 0
  (closed 0 t) (l/2) (@euclidean_closed_metric_ball_compact R m 0 t) hp.
pose P : set X := [set` F].
have fp : finite_set P := finite_fset F.
pose G := fset_set P.
pose I := [the finType of (G : Type)].
have member (i : I) : P (val i).
  by rewrite -{1}(fset_setK fp); exact: valP.
pose z := fun j : 'I_(#|I|) => val (enum_val j).
have centre (x : X) (px : P x) : mdist (0:X) x <= t := where0 x px.
have inj u v (pu : P u) (pv : P v) : u != v -> l/2 < mdist u v := apart u v pu pv.
exists #|I|,z; constructor.
- move=> i; move: (centre (z i) (member (enum_val i))).
  by rewrite metric_sym inner_metric_distanceE subr0.
- move=> x low.
  have cx : closed 0 t x by rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE subr0.
  have [y py hit] := cover _ cx.
  have fy : y \in G by rewrite /G in_fset_set //; exact: mem_set.
  pose i : I := Sub y fy.
  by exists (enum_rank i); rewrite /z enum_rankK /i SubK.
- have bn : 0 <= 2*r by lra.
  have room : t+l/4 <= 2*r by lra.
  have bound := @aer_inward_packing P inj P 0 t (2*r) (fun _ hx => hx) bn room centre.
  have eqn : 4*(2*r) = 8*r by ring.
  rewrite /I -cardfE /G.
  rewrite eqn [(8*r)^+m]exprMn in bound.
  exact bound.
move=> x.
have count := @aer_inward_overlap P inj L fp ln x.
rewrite big_seq_fsetE in count.
rewrite /z -(big_enum_val (A:=predT) (fun i : I => aer_inward_hit (L* l) (val i) x)).
exact count.
Qed.
End InwardCover.
