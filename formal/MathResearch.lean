import MathResearch.Blocks
import MathResearch.Chord.Exceptions
import MathResearch.Chord.Parity
import MathResearch.Counterexample
import MathResearch.Distance.Repeat
import MathResearch.Edge.Clique
import MathResearch.Hooks.Assembly
import MathResearch.Hooks.Small
import MathResearch.Insertion.Count
import MathResearch.Insertion.Examples
import MathResearch.Insertion.Fast
import MathResearch.Insertion.Infinite
import MathResearch.Langford.Nordh
import MathResearch.Minimum
import MathResearch.Near.Nordh
import MathResearch.Rigid.Positions
import MathResearch.Skolem.Nordh
import MathResearch.XRay.Classification

/-! Print the axiom dependencies of each formalized result. -/
#print axioms MathResearch.Langford.near_langford
#print axioms MathResearch.Langford.criterion
#print axioms MathResearch.Langford.sum_tests
#print axioms MathResearch.Langford.necessary
#print axioms MathResearch.Langford.read_word
#print axioms MathResearch.Langford.track
#print axioms MathResearch.Langford.accepted
#print axioms MathResearch.Langford.verified
#print axioms MathResearch.Langford.sufficient
#print axioms MathResearch.Hooks.Swing.criterion
#print axioms MathResearch.Hooks.swing_pack
#print axioms MathResearch.Hooks.relay
#print axioms MathResearch.Hooks.relay_pack
#print axioms MathResearch.Hooks.avoids
#print axioms MathResearch.Hooks.from_pack
#print axioms MathResearch.Hooks.test_iff
#print axioms MathResearch.Hooks.small
#print axioms MathResearch.Hooks.obstruction
#print axioms MathResearch.Hooks.refutation
#print axioms MathResearch.Near.replace_left
#print axioms MathResearch.Near.recipe
#print axioms MathResearch.Near.Frame.assemble
#print axioms MathResearch.Near.Scheme.run
#print axioms MathResearch.Near.table
#print axioms MathResearch.Near.large
#print axioms MathResearch.Near.Small.complete
#print axioms MathResearch.Near.from_pack
#print axioms MathResearch.Near.necessary
#print axioms MathResearch.Near.sufficient
#print axioms MathResearch.Near.conjecture_9
#print axioms MathResearch.Near.reid_shalaby
#print axioms MathResearch.XRay.family_two
#print axioms MathResearch.XRay.turned_two
#print axioms MathResearch.XRay.low
#print axioms MathResearch.XRay.high
#print axioms MathResearch.XRay.center
#print axioms MathResearch.XRay.support_iff
#print axioms MathResearch.XRay.refutation
#print axioms MathResearch.XRay.unbounded
#print axioms MathResearch.XRay.exposed_doubly
#print axioms MathResearch.XRay.unique_doubly
#print axioms MathResearch.XRay.first_order
#print axioms MathResearch.XRay.classification
#print axioms MathResearch.XRay.distinct
#print axioms MathResearch.Skolem.order
#print axioms MathResearch.Skolem.bucket_eq
#print axioms MathResearch.Skolem.count_mod
#print axioms MathResearch.Skolem.two_lengths
#print axioms MathResearch.Skolem.odd_count
#print axioms MathResearch.Skolem.residue
#print axioms MathResearch.Skolem.refined_count
#print axioms MathResearch.Skolem.conjecture_13
#print axioms MathResearch.Skolem.four_k_plus_one
#print axioms MathResearch.Chord.Disk.cohn_lempel
#print axioms MathResearch.Chord.Disk.genus_eq
#print axioms MathResearch.Chord.even_rank
#print axioms MathResearch.Chord.Diagram.euler
#print axioms MathResearch.Chord.Diagram.three_of_separated
#print axioms MathResearch.Chord.Diagram.Two.mixed
#print axioms MathResearch.Chord.Diagram.conjecture_3_2
#print axioms MathResearch.Chord.Diagram.conjecture_3_3
#print axioms MathResearch.Chord.Diagram.conjecture_3_4
#print axioms MathResearch.Chord.Diagram.no_small
#print axioms MathResearch.Chord.Diagram.exceptional_two
#print axioms MathResearch.Chord.Diagram.exceptional_four
#print axioms MathResearch.Rigid.color_count
#print axioms MathResearch.Rigid.Form.boundary_rank
#print axioms MathResearch.Rigid.genus_exists_unique
#print axioms MathResearch.Rigid.planar_coset
#print axioms MathResearch.Rigid.no_half
#print axioms MathResearch.Rigid.Gap.matched_chain
#print axioms MathResearch.Rigid.Three.frequencies
#print axioms MathResearch.Rigid.equal_spectrum_iff
#print axioms MathResearch.Rigid.positive
#print axioms MathResearch.Rigid.zero_case
#print axioms MathResearch.Rigid.refutation
#print axioms MathResearch.Rigid.word_classification
#print axioms MathResearch.Rigid.word_zero_case
#print axioms MathResearch.Rigid.Edge.border_rank
#print axioms MathResearch.Rigid.Edge.shear_rank
#print axioms MathResearch.Rigid.Edge.unifacial_iff
#print axioms MathResearch.Rigid.Edge.cut_rank
#print axioms MathResearch.Rigid.Edge.cut_handles
#print axioms MathResearch.Rigid.Edge.gram_rank
#print axioms MathResearch.Rigid.Edge.Model.state_types
#print axioms MathResearch.Rigid.Edge.exact_score
#print axioms MathResearch.Rigid.Edge.Model.frequencies
#print axioms MathResearch.Rigid.Edge.Model.minimum_iff
#print axioms MathResearch.Rigid.Edge.Model.maximum_iff
#print axioms MathResearch.Rigid.Edge.Model.question_two
#print axioms MathResearch.Rigid.Edge.word_criteria
#print axioms MathResearch.Rigid.Edge.degree_nonzero
#print axioms MathResearch.Rigid.Edge.across
#print axioms MathResearch.Rigid.Edge.all_gaps
#print axioms MathResearch.Rigid.Edge.clique_of_minimum
#print axioms MathResearch.Nesting.Word.block_iff_literal
#print axioms MathResearch.Nesting.Word.round_iff_maximal
#print axioms MathResearch.Nesting.index_seventeen
#print axioms MathResearch.Nesting.minimum_seventeen
#print axioms MathResearch.Nesting.first_failure
#print axioms MathResearch.Nesting.refutation
#print axioms MathResearch.Nesting.Word.index_formula
#print axioms MathResearch.Nesting.Word.insertion_bounds
#print axioms MathResearch.Nesting.Word.covered_iff
#print axioms MathResearch.Nesting.Word.question_one
#print axioms MathResearch.Nesting.Word.uncovered_iff
#print axioms MathResearch.Nesting.Word.pairs_counterexample
#print axioms MathResearch.Nesting.Word.one_stable
#print axioms MathResearch.Nesting.Word.stable_one_iff
#print axioms MathResearch.Nesting.Word.pairs_covered_iff
#print axioms MathResearch.Nesting.Word.pairs_count
#print axioms MathResearch.Nesting.Word.stable_every_saving
#print axioms MathResearch.Nesting.Word.five_stable
#print axioms MathResearch.Nesting.Word.eleven_stable
#print axioms MathResearch.Nesting.Word.witness_extension
#print axioms MathResearch.Nesting.Word.Intervals.return_step
#print axioms MathResearch.Nesting.Word.Intervals.repeat_step
#print axioms MathResearch.Nesting.Word.Intervals.forest_step
#print axioms MathResearch.Nesting.Word.Intervals.index_correct
#print axioms MathResearch.Nesting.Word.Intervals.fast_correct
#print axioms MathResearch.Distance.decideEqn_iff
#print axioms MathResearch.Distance.test_iff
#print axioms MathResearch.Distance.distance_none
#print axioms MathResearch.Distance.distance_min
#print axioms MathResearch.Distance.conjecture_2_2_9
#print axioms MathResearch.Distance.Pattern.modulus_exists
#print axioms MathResearch.Distance.Pattern.components
#print axioms MathResearch.Distance.Pattern.class_count
#print axioms MathResearch.Distance.Pattern.confluence_iff
#print axioms MathResearch.Distance.Pattern.drop_repeat
#print axioms MathResearch.Distance.Pattern.infinite_repeat
#print axioms MathResearch.Chung.refutation
#print axioms MathResearch.Chung.numerical_gcd
