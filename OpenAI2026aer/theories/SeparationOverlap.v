(** OpenAI (2026), Proposition 4.3. Overlap of the inner
    balls at two neighbouring centres. *)
From mathcomp Require Import all_boot all_fingroup all_order all_algebra finmap
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import NonnegativeSum NonnegativeSumSupport NonnegativeSumCountable.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness MetricDensities MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From OpenAI2026aer Require Import DensityCount FibreEntries.

From Federer Require Import MeasureUP MeasureBasic MeasureSplit MeasureFiniteUnionBound.
From OpenAI2026aer Require Import DensityEntries ListMatching FibrePermutation ConfigurationFibre.

From Federer Require Import CoveringFamilyUP.
From OpenAI2026aer Require Import CountThreshold.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationOverlap.
Variables (R : realType) (m : nat) (h H : R).
Local Notation factor := (2*H*4^+m).

(** Source for [aer_separation_fraction]: blueprint
    eq:ct:majority-overlap. This proportion serves both
    in the choice of the lists and in the scalar estimate. *)
Lemma aer_separation_fraction :
  0 < h -> exists delta : R, 0 < delta /\ factor*delta < h.
Proof.
move=> hp.
have [delta [dp small]] := aer_count_threshold factor hp.
by exists delta; split=> //; exact (small _ (ltW dp) (lexx _)).
Qed.

Variables (Y : metricType R) (X : choiceType) (psi : Y -> X)
  (nu : set X -> \bar R).
Local Notation A x u := (psi @` (@metric_open_ball R Y x u)).
Variables (x y : Y) (r s t delta : R).

(** Source for [aer_separation_intersection]: blueprint
    eq:ct:majority-overlap. Take r equal to half the smaller
    radius. The inclusion holds for an arbitrary chart. *)
Lemma aer_separation_intersection :
  r <= s -> 2*r <= t -> mdist x y <= r ->
  A x r `<=` A x s `&` A y t.
Proof.
move=> rs rt near z [u xu <-].
change (is_true (mdist x u < r)) in xu.
split; exists u=> //; first exact (lt_le_trans xu rs).
have tri := metric_triangle y x u.
rewrite (metric_sym y x) in tri.
change (is_true (mdist y u < t)).
by lra.
Qed.

(** Source for [aer_separation_overlap]: blueprint
    eq:ct:majority-overlap. Both exceptional sets together
    have smaller volume than the intersection. *)
Theorem aer_separation_overlap :
  is_measure nu -> 0 <= H -> 0 < delta -> factor*delta < h ->
  0 < r -> 2*r <= s -> 2*r <= t -> s <= 4*r -> t <= 4*r ->
  mdist x y <= r ->
  ((h*r^+m)%:E <= nu (A x r))%E ->
  (nu (A x s) <= (H*s^+m)%:E)%E ->
  (nu (A y t) <= (H*t^+m)%:E)%E ->
  (delta%:E * nu (A x s) + delta%:E * nu (A y t) < nu (A x s `&` A y t))%E.
Proof.
move=> mm hn dp small rp rs rt sr tr near lo hi hi'.
have rs' : r <= s by apply: (le_trans _ rs); apply: (ler_peMl (ltW rp)); rewrite ler1n.
have sub := aer_separation_intersection rs' rt near.
have dn : (0 <= delta%:E)%E by rewrite lee_fin ltW.
have high u (up : 2*r <= u) (ur : u <= 4*r) :
    ((H*u^+m)%:E <= (H*(4*r)^+m)%:E)%E.
  rewrite lee_fin.
  have un := le_trans (mulr_ge0 (ler0n R 2) (ltW rp)) up.
  exact (ler_wpM2l hn (lerXn2r m un (le_trans un ur) ur)).
have ab := le_trans hi (high _ rs sr).
have ac := le_trans hi' (high _ rt tr).
apply: (le_lt_trans (leeD (lee_wpmul2l dn ab) (lee_wpmul2l dn ac))).
apply: (lt_le_trans _ (le_trans lo (measure_mono mm sub))).
rewrite -!EFinM -EFinD lte_fin exprMn.
have smaller : factor*delta*r^+m < h*r^+m by rewrite (ltr_pM2r (exprn_gt0 m rp)).
apply: (le_lt_trans _ smaller).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_separation_integer]: blueprint ct:separated,
    before eq:ct:group-budget. This argument also applies if
    the two count functions are known to agree only on the overlap. *)
Lemma aer_separation_integer (P Q : set X) (f g : X -> \bar R)
    (a b : nat) (e d : \bar R) :
  is_measure nu -> (e+d < nu (P `&` Q))%E ->
  (nu (P `&` [set z | f z <> (a%:R)%:E]) <= e)%E ->
  (nu (Q `&` [set z | g z <> (b%:R)%:E]) <= d)%E ->
  (forall z, P z -> Q z -> f z = g z) -> a = b.
Proof.
move=> mm inc fa gb same.
apply: contrapT=> neq.
have cover : P `&` Q `<=`
    (P `&` [set z | f z <> (a%:R)%:E]) `|` (Q `&` [set z | g z <> (b%:R)%:E]).
  move=> z [pz qz]; case: (pselect (f z = (a%:R)%:E))=> eq.
  - right; split=> // other; apply: neq.
    have ha := same z pz qz.
    rewrite eq other in ha.
    apply/eqP; rewrite -(@eqr_nat R); apply/eqP.
    exact (EFin_inj ha).
  by left.
by move: inc; rewrite ltNge (le_trans (measure_binary_cover mm cover) (leeD fa gb)).
Qed.
End SeparationOverlap.
